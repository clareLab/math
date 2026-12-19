import { createHash } from "node:crypto";
import { copyFile, mkdir, readFile, readdir, rm, stat, writeFile } from "node:fs/promises";
import { dirname, join, relative, sep } from "node:path";
import { fileURLToPath } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const root = join(here, "..", "..");
const out = process.argv[2] ?? join(root, "_site");

const digest = (data) => createHash("sha256").update(data).digest("hex").slice(0, 10);
const version = new Map();
for (const name of (await readdir(join(here, "fonts"))).sort()) version.set(`fonts/${name}`, digest(await readFile(join(here, "fonts", name))));
const css = (await readFile(join(here, "style.css"), "utf8")).replace(/url\((fonts\/[^)]+)\)/g, (m, path) => `url(${path}?v=${version.get(path)})`);
version.set("style.css", digest(css));
version.set("favicon.svg", digest(await readFile(join(here, "favicon.svg"))));
const asset = (depth, path) => `${depth}${path}?v=${version.get(path)}`;

const posix = (p) => p.split(sep).join("/");
const lines = (s) => s.split(/\r?\n/);
const esc = (s) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
const words = (s) => esc(s).replace(/\d{4}-\d{2}-\d{2}/g, '<span class="nowrap">$&</span>');
const byName = (a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0);

const cff = await readFile(join(root, "CITATION.cff"), "utf8");
const repo = cff.match(/^repository-code:\s*"?([^"\r\n]+?)"?\s*$/m)[1].replace(/\/$/, "");
const author = cff.match(/^\s*-\s*name:\s*"?([^"\r\n]+?)"?\s*$/m)?.[1] ?? "";
const license = cff.match(/^license:\s*"?([^"\r\n]+?)"?\s*$/m)?.[1] ?? "";
const site = "https://math.clarelab.moe";
const home = "https://clarelab.moe";

const exists = async (p) => {
  try {
    return await stat(p);
  } catch {
    return null;
  }
};

const repoUrl = async (path, line) => {
  const info = await exists(join(root, path));
  return `${repo}/${info?.isDirectory() ? "tree" : "blob"}/main/${path}${line ? `#L${line}` : ""}`;
};

const LINK = /\[([^\]]+)\]\(([^)\s]+)\)/;

const inline = async (text) => {
  let html = "";
  for (const part of text.split(/(`[^`]*`)/)) {
    if (/^`[^`]*`$/.test(part)) {
      html += `<code>${words(part.slice(1, -1))}</code>`;
      continue;
    }
    let rest = part;
    for (let m = rest.match(LINK); m; m = rest.match(LINK)) {
      html += words(rest.slice(0, m.index));
      const href = /^[a-z][a-z0-9+.-]*:/i.test(m[2]) ? m[2] : await repoUrl(m[2].replace(/^\.\//, ""));
      html += `<a href="${esc(href)}" target="_blank" rel="noopener">${words(m[1])}</a>`;
      rest = rest.slice(m.index + m[0].length);
    }
    html += words(rest);
  }
  return html;
};

const plain = (text) => text.replace(/\[([^\]]+)\]\(([^)\s]+)\)/g, "$1").replace(/`([^`]*)`/g, "$1");

const parseMarkdown = (text) => {
  const blocks = [];
  let para = null;
  let list = null;
  for (const line of lines(text)) {
    const item = line.match(/^( *)- (.*)$/);
    if (!line.trim()) {
      para = null;
      continue;
    }
    if (item) {
      para = null;
      if (!list) {
        list = { type: "list", items: [] };
        blocks.push(list);
      }
      list.items.push({ depth: Math.floor(item[1].length / 2), text: item[2].trim() });
      continue;
    }
    if (list && /^ +\S/.test(line)) {
      list.items[list.items.length - 1].text += ` ${line.trim()}`;
      continue;
    }
    list = null;
    const heading = line.match(/^(#+)\s+(.*)$/);
    if (heading) {
      para = null;
      blocks.push({ type: "heading", level: heading[1].length, text: heading[2].trim() });
      continue;
    }
    if (para) para.text += ` ${line.trim()}`;
    else {
      para = { type: "para", text: line.trim() };
      blocks.push(para);
    }
  }
  return blocks;
};

const authorship = new Map();
for (const line of lines(await readFile(join(root, "AUTHORSHIP"), "utf8"))) {
  const m = line.match(/^(B\d{4}) (\d{4}-\d{2}-\d{2}) ([0-9a-f]{64})\s*$/);
  if (m) authorship.set(m[1], { date: m[2], commitment: m[3] });
}

const walk = async (dir) => {
  const files = [];
  for (const entry of (await readdir(dir, { withFileTypes: true })).sort(byName)) {
    if (entry.name.startsWith(".")) continue;
    const path = join(dir, entry.name);
    if (entry.isDirectory()) files.push(...(await walk(path)));
    else if (entry.name.endsWith(".lean")) files.push(path);
  }
  return files;
};

const copyDir = async (from, to) => {
  await mkdir(to, { recursive: true });
  for (const entry of (await readdir(from, { withFileTypes: true })).sort(byName)) {
    if (entry.isDirectory()) await copyDir(join(from, entry.name), join(to, entry.name));
    else await copyFile(join(from, entry.name), join(to, entry.name));
  }
};

const DECL =
  /^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|public|scoped|local)\s+)*(def|abbrev|theorem|lemma|structure|inductive|class|instance|opaque|axiom|irreducible_def)\b\s*([^\s:({[⦃]*)/;
const SCOPE = /^(?:variable|open|universe|universes)\b/;
const NOTATION = /^(?:(?:local|scoped)\s+)?(?:notation\d*|infix[lr]?|prefix|postfix|macro|macro_rules|syntax|elab)\b/;
const ATTR = /^@\[[^\]]*\]\s*$/;
const PREFIX = /^(?:open|set_option|variable|omit|include|attribute)\b.*\sin\s*$/;
const CONTINUE = /^(?:\||where\b|deriving\b|termination_by\b|decreasing_by\b)/;
const TOKEN = /\.?[A-Za-z_Ͱ-Ͽ][A-Za-z0-9_'!?Ͱ-Ͽ₀-ₜ.]*/gu;
const INSTANCES = /^attribute\s*\[[^\]]*\binstance\b[^\]]*\]/;

const scan = (text, owners = false) => {
  const names = new Set();
  const dots = new Set();
  for (const m of text.matchAll(TOKEN)) {
    const token = m[0].replace(/\.+$/, "");
    if (token.startsWith(".")) {
      dots.add(token.slice(1).split(".")[0]);
      continue;
    }
    const parts = token.split(".");
    for (let i = 0; i < parts.length; i++)
      for (let j = owners ? i + 1 : parts.length; j <= parts.length; j++) names.add(parts.slice(i, j).join("."));
  }
  return { names, dots };
};

const signature = (text) => {
  let depth = 0;
  for (const m of text.matchAll(/[([{⦃⟨]|[)\]}⦄⟩]|:=|\n\s*\||(?<![\w'.])where\b/g)) {
    if ("([{⦃⟨".includes(m[0])) depth++;
    else if (")]}⦄⟩".includes(m[0])) depth--;
    else if (!depth) return text.slice(0, m.index);
  }
  return text;
};

const parseLean = (path, source) => {
  const src = lines(source);
  const blocks = [];
  let cur = null;
  let comment = null;
  let header = false;
  const opens = (line) => {
    if (line.startsWith("/-")) {
      const doc = line.startsWith("/--");
      const close = line.indexOf("-/", doc ? 3 : 2);
      if (close < 0) {
        comment = doc ? "doc" : "plain";
        return false;
      }
      return doc && !line.slice(close + 2).trim();
    }
    return ATTR.test(line) || PREFIX.test(line);
  };
  for (let i = 0; i < src.length; i++) {
    const line = src[i];
    if (comment) {
      cur.lines.push(line);
      const close = line.indexOf("-/");
      if (close >= 0) {
        header = comment === "doc" && !line.slice(close + 2).trim();
        comment = null;
      }
      continue;
    }
    if (!line || /^\s/.test(line) || CONTINUE.test(line)) {
      if (cur) cur.lines.push(line);
      continue;
    }
    if (!header) {
      cur = { path, start: i + 1, lines: [] };
      blocks.push(cur);
    }
    cur.lines.push(line);
    header = opens(line);
  }
  const scopes = [];
  let serial = 0;
  for (const block of blocks) {
    const L = block.lines;
    let k = 0;
    while (k < L.length && (ATTR.test(L[k]) || PREFIX.test(L[k]))) k++;
    let body = L;
    let lineOf = (j) => block.start + j;
    block.doc = "";
    if (L[k]?.startsWith("/--")) {
      let end = k;
      while (end < L.length && L[end].indexOf("-/", end === k ? 3 : 0) < 0) end++;
      if (end < L.length) {
        const close = L[end].indexOf("-/", end === k ? 3 : 0);
        const tail = L[end].slice(close + 2).trim();
        block.doc = [...L.slice(k, end), L[end].slice(0, close)].join("\n").replace(/^\/--/, "").trim();
        body = [...L.slice(0, k), ...(tail ? [tail] : []), ...L.slice(end + 1)];
        const shift = tail ? end - k : end - k + 1;
        lineOf = (j) => block.start + (j < k ? j : j + shift);
      }
    }
    block.code = block.doc.match(/^(R\d{4})\b/)?.[1] ?? null;
    block.shown = block.code ? body : L;
    block.shownStart = block.code ? lineOf(0) : block.start;
    const headIndex = body.findIndex((l, j) => j >= k && !ATTR.test(l));
    block.declLine = lineOf(Math.max(headIndex, k));
    block.head = body.slice(k).join("\n").trimStart();
    const ns = block.head.match(/^namespace\s+(\S+)/);
    if (ns) scopes.push({ id: ++serial, ns: ns[1] });
    else if (/^(?:@\[[^\]]*\]\s*)?(?:public\s+)?(?:noncomputable\s+)?section\b/.test(block.head)) scopes.push({ id: ++serial, ns: null });
    else if (/^end\b/.test(block.head)) scopes.pop();
    block.scope = scopes.map((s) => s.id);
    const decl = block.head.match(DECL);
    block.kind = decl ? "decl" : SCOPE.test(block.head) ? "scope" : NOTATION.test(block.head) ? "notation" : "other";
    block.literals =
      block.kind === "notation" ? [...block.head.matchAll(/"([^"]+)"/g)].map((m) => m[1].trim()).filter(Boolean) : [];
    block.name = null;
    block.full = null;
    if (decl) {
      block.keyword = decl[1];
      const name = decl[2]?.replace(/\.$/, "") || null;
      const prefix = scopes.filter((s) => s.ns).map((s) => s.ns);
      block.name = name?.replace(/^_root_\./, "") ?? null;
      block.full = name ? (name.startsWith("_root_.") ? block.name : [...prefix, name].join(".")) : null;
    }
    block.text = body.join("\n");
    Object.assign(block, scan(block.text));
    block.instance = block.keyword === "instance" || INSTANCES.test(block.head);
    if (block.instance) block.about = decl ? scan(signature(block.head)) : scan(block.head.replace(INSTANCES, ""), true);
  }
  return blocks;
};

const covers = (command, block) =>
  block.path === command.path && block.start > command.start && command.scope.every((id, k) => block.scope[k] === id);

const closure = (blocks, seeds) => {
  const known = new Set(blocks.filter((b) => b.kind === "decl" && b.name).map((b) => b.name));
  const chosen = new Set(seeds);
  const refers = (block, target, have) => {
    if (!target.name || block === target) return false;
    if (block.names.has(target.name) || block.names.has(target.full)) return true;
    const dotted = target.name.includes(".");
    const parts = (dotted ? target.name : target.full).split(".");
    if (parts.length < 2) return false;
    const last = parts.pop();
    const owner = dotted ? parts.join(".") : parts.at(-1);
    return (block.dots.has(last) || (dotted && block.names.has(last))) && (!known.has(owner) || have.has(owner));
  };
  const about = (t, have) => {
    const refs = blocks.filter((d) => d.kind === "decl" && d.name && d !== t && refers(t.about, d, have));
    return refs.length > 0 && refs.every((d) => have.has(d.name));
  };
  for (;;) {
    const picked = [...chosen];
    const have = new Set(picked.map((b) => b.name).filter(Boolean));
    const text = picked.map((b) => b.text).join("\n");
    const pulled = (t) =>
      (t.instance && about(t, have)) ||
      (t.kind === "decl"
        ? picked.some((b) => refers(b, t, have))
        : t.kind === "notation" && t.literals.some((s) => text.includes(s)));
    const add = blocks.filter((t) => !chosen.has(t) && pulled(t));
    if (!add.length) break;
    for (const t of add) chosen.add(t);
  }
  for (const command of blocks.filter((b) => b.kind === "scope"))
    if ([...chosen].some((b) => covers(command, b))) chosen.add(command);
  return chosen;
};

const groupText = (blocks) => {
  let text = "";
  let prev = null;
  for (const block of blocks) {
    if (prev) {
      const blank = prev.lines.length - 1 - prev.lines.findLastIndex((l) => l.trim());
      text += block.start === prev.start + prev.lines.length ? "\n".repeat(blank + 1) : "\n\n";
    }
    text += block.shown.join("\n").replace(/\s+$/, "");
    prev = block;
  }
  return text;
};

const sources = new Map();
const leanBlocks = async (file) => {
  if (!sources.has(file)) {
    const text = await readFile(file, "utf8");
    sources.set(file, { text, blocks: parseLean(file, text) });
  }
  return sources.get(file).blocks;
};

const fileOrder = (files) => {
  const deps = new Map();
  for (const file of files) {
    const imports = [...sources.get(file).text.matchAll(/^(?:public\s+)?import\s+(\S+)/gm)].map(
      (m) => `/${m[1].split(".").join("/")}.lean`,
    );
    deps.set(
      file,
      files.filter((f) => imports.some((suffix) => posix(f).endsWith(suffix))),
    );
  }
  const order = [];
  const seen = new Set();
  const visit = (file) => {
    if (seen.has(file)) return;
    seen.add(file);
    for (const dep of deps.get(file)) visit(dep);
    order.push(file);
  };
  for (const file of files) visit(file);
  return order;
};

const grouped = (chosen, order) => {
  const rank = new Map(order.map((f, k) => [f, k]));
  const groups = [];
  for (const b of [...chosen].sort((a, b) => rank.get(a.path) - rank.get(b.path) || a.start - b.start)) {
    const last = groups[groups.length - 1];
    if (last && last.path === b.path) last.blocks.push(b);
    else groups.push({ path: b.path, blocks: [b] });
  }
  return groups;
};

const statementOf = async (batchPath, code) => {
  let seed = null;
  let verify = null;
  for (const file of await walk(join(root, batchPath))) {
    const blocks = await leanBlocks(file);
    blocks.forEach((b, k) => {
      if (!seed && b.code === code && b.kind === "decl") seed = b;
      if (!verify && b.kind === "decl" && b.name === code) {
        const next = blocks[k + 1];
        const print = next && new RegExp(`^#print\\s+axioms\\s+${code}\\b`).test(next.head);
        verify = { blocks, seeds: print ? [b, next] : [b] };
      }
    });
  }
  if (!seed) return null;
  const files = await walk(dirname(seed.path));
  for (const f of files) await leanBlocks(f);
  const order = fileOrder(files);
  const all = order.flatMap((f) => sources.get(f).blocks);
  const groups = grouped(closure(all, [seed]), order);
  if (verify) groups.push(...grouped(closure(verify.blocks, verify.seeds), [verify.seeds[0].path]));
  return { seed, groups };
};

const markdown = parseMarkdown(await readFile(join(root, "README.md"), "utf8"));
const title = markdown.find((b) => b.type === "heading" && b.level === 1)?.text ?? "";
const batches = [];
const before = [];
const after = [];
for (const block of markdown) {
  if (block.type === "heading" && block.level === 1) continue;
  if (block.type === "list" && /^\[B\d{4}\]\([^)]+\)$/.test(block.items[0]?.text ?? "")) {
    let batch = null;
    let result = null;
    for (const item of block.items) {
      const b = item.depth === 0 && item.text.match(/^\[(B\d{4})\]\(([^)]+)\)$/);
      const r = item.depth === 1 && item.text.match(/^(R\d{4}) (.+)$/);
      if (b) {
        batch = { code: b[1], path: b[2].replace(/^\.\//, ""), results: [], ...authorship.get(b[1]) };
        batches.push(batch);
        result = null;
      } else if (r && batch) {
        result = { code: r[1], name: r[2], notes: [], batch };
        batch.results.push(result);
      } else if (item.depth >= 2 && result) result.notes.push(item.text);
    }
    continue;
  }
  (batches.length ? after : before).push(block);
}

const prose = async (list) => {
  let html = "";
  for (const block of list) {
    if (block.type === "para") html += `<p>${await inline(block.text)}</p>\n`;
    else if (block.type === "heading") html += `<h2>${await inline(block.text)}</h2>\n`;
    else if (block.type === "list")
      for (const item of block.items) html += `<p class="depth${Math.min(item.depth, 2)}">${await inline(item.text)}</p>\n`;
  }
  return html;
};

const desc = (x, y) => (x < y ? 1 : x > y ? -1 : 0);
const order = [...batches].sort((a, b) => desc(a.date ?? "9999", b.date ?? "9999") || desc(a.code, b.code));
const newest = (batch) => [...batch.results].sort((a, b) => desc(a.code, b.code));

const stops = (name) => {
  const out = [];
  let code = false;
  for (let i = 0; i + 1 < name.length; i++) {
    if (name[i] === "`") code = !code;
    else if (!code && (name[i] === ":" || name[i] === ",") && name[i + 1] === " ") out.push(i);
  }
  return out;
};

const cut = new Map();
for (const r of batches.flatMap((b) => b.results)) {
  const at = stops(r.name);
  cut.set(r.name, { at, end: at.find((i) => r.name[i] === ":") ?? null });
}
const shortText = (name) => {
  const c = cut.get(name);
  return plain(c && c.end !== null ? name.slice(0, c.end) : name);
};
for (let grew = true; grew; ) {
  grew = false;
  const seen = new Map();
  for (const name of cut.keys()) seen.set(shortText(name), [...(seen.get(shortText(name)) ?? []), name]);
  for (const names of seen.values()) {
    if (names.length < 2) continue;
    for (const name of names) {
      const c = cut.get(name);
      if (c.end === null) continue;
      c.end = c.at.find((i) => i > c.end) ?? null;
      grew = true;
    }
  }
}

const headline = (name) => shortText(name);

const publisher = { "@type": "Organization", name: author, url: home };
const website = { "@type": "WebSite", name: title, url: `${site}/`, publisher };

const icons = `<span class="icons"><a href="${esc(repo)}" target="_blank" rel="noopener" title="GitHub" aria-label="GitHub"><svg viewBox="0 0 16 16" aria-hidden="true"><path fill="currentColor" d="M6.766 11.328c-2.063-.25-3.516-1.734-3.516-3.656 0-.781.281-1.625.75-2.188-.203-.515-.172-1.609.063-2.062.625-.078 1.468.25 1.968.703.594-.187 1.219-.281 1.985-.281.765 0 1.39.094 1.953.265.484-.437 1.344-.765 1.969-.687.218.422.25 1.515.046 2.047.5.593.766 1.39.766 2.203 0 1.922-1.453 3.375-3.547 3.64.531.344.89 1.094.89 1.954v1.625c0 .468.391.734.86.547C13.781 14.359 16 11.53 16 8.03 16 3.61 12.406 0 7.984 0 3.563 0 0 3.61 0 8.031a7.88 7.88 0 0 0 5.172 7.422c.422.156.828-.125.828-.547v-1.25c-.219.094-.5.156-.75.156-1.031 0-1.64-.562-2.078-1.609-.172-.422-.36-.672-.719-.719-.187-.015-.25-.093-.25-.187 0-.188.313-.328.625-.328.453 0 .844.281 1.25.86.313.452.64.655 1.031.655s.641-.14 1-.5c.266-.265.47-.5.657-.656"/></svg></a><a class="home" href="${home}" target="_blank" rel="noopener" title="clareLab" aria-label="clareLab"><svg viewBox="5 1 22 30" aria-hidden="true"><path d="M16 1Q21 9 27 16Q21 23 16 31Q11 23 5 16Q11 9 16 1Z"/></svg></a></span>`;

const nav = (depth, current) => {
  const open = batches.find((b) => b.results.some((r) => r.code === current));
  let html = `<div class="rail"><nav class="side"><ol>\n`;
  for (const batch of order) {
    const here = batch === open;
    html += `<li><a class="group" href="${depth}#${batch.code}"${here ? ' aria-current="true"' : ""}><span>${batch.code}</span>${batch.date ? `<span class="date">${batch.date}</span>` : ""}</a>`;
    if (here) {
      html += `<ol class="results">`;
      for (const r of newest(batch)) {
        html += `<li><a href="${depth}${r.code}/" title="${esc(headline(r.name))}"${r.code === current ? ' aria-current="page"' : ""}><span>${r.code}</span><span class="title">${words(headline(r.name))}</span></a></li>`;
      }
      html += "</ol>";
    }
    html += "</li>\n";
  }
  return `${html}</ol></nav></div>\n`;
};

const page = ({ name, description, path, depth, current, data, body }) => {
  const url = path === null ? null : `${site}/${path}`;
  const meta = [
    `<title>${esc(name)}</title>`,
    description && `<meta name="description" content="${esc(description)}">`,
    author && `<meta name="author" content="${esc(author)}">`,
    url && `<link rel="canonical" href="${esc(url)}">`,
    `<meta property="og:type" content="website">`,
    `<meta property="og:site_name" content="${esc(title)}">`,
    `<meta property="og:title" content="${esc(name)}">`,
    description && `<meta property="og:description" content="${esc(description)}">`,
    url && `<meta property="og:url" content="${esc(url)}">`,
    `<meta name="twitter:card" content="summary">`,
    `<link rel="icon" href="${asset(depth, "favicon.svg")}" type="image/svg+xml">`,
    `<link rel="preload" href="${asset(depth, "fonts/jetbrains-mono-latin.woff2")}" as="font" type="font/woff2" crossorigin>`,
    `<link rel="preload" href="${asset(depth, "fonts/juliamono.woff2")}" as="font" type="font/woff2" crossorigin>`,
    `<link rel="stylesheet" href="${asset(depth, "style.css")}">`,
    `<link rel="alternate" type="application/atom+xml" title="${esc(title)}" href="${depth}feed.xml">`,
    data &&
      `<script type="application/ld+json">${JSON.stringify({ "@context": "https://schema.org", ...data }).replace(/</g, "\\u003c")}</script>`,
  ].filter(Boolean);
  const mark = path === "" ? `<h1 class="mark">${esc(title)}</h1>` : `<a class="mark" href="${depth}">${esc(title)}</a>`;
  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
${meta.join("\n")}
</head>
<body>
<div class="page">
<header class="top">${mark}${icons}</header>
${nav(depth, current)}${body}</div>
</body>
</html>
`;
};

await rm(out, { recursive: true, force: true });
await mkdir(out, { recursive: true });

const authorshipUrl = await repoUrl("AUTHORSHIP");
const licenseUrl = license ? `https://spdx.org/licenses/${license}` : undefined;
const index = [];
const pages = [];
for (const batch of batches) {
  const batchUrl = await repoUrl(batch.path);
  const batchLink = `<a href="${esc(batchUrl)}" target="_blank" rel="noopener">${batch.code}</a>`;
  const entries = [];
  for (const result of batch.results) {
    const name = await inline(result.name);
    const notes = [];
    for (const note of result.notes) notes.push(`<p class="note">${await inline(note)}</p>`);
    const statement = await statementOf(batch.path, result.code);
    let lean = "";
    for (const group of statement?.groups ?? []) {
      const label = posix(relative(join(root, batch.path), group.path));
      const href = await repoUrl(posix(relative(root, group.path)), group.blocks[0].shownStart);
      lean += `<div class="file"><a href="${esc(href)}" target="_blank" rel="noopener">${esc(label)}</a></div>\n<pre><code>${esc(groupText(group.blocks))}</code></pre>\n`;
    }
    const hash = batch.commitment ? `${batch.commitment.slice(0, 32)}<wbr>${batch.commitment.slice(32)}` : "";
    const body = `<main>
<div class="head"><span>${result.code}</span><span class="meta">${batchLink}${batch.date ? `, ${batch.date}` : ""}</span></div>
<h1 class="name">${name}</h1>
${notes.map((n) => `${n}\n`).join("")}${hash ? `<p class="note"><a href="${esc(authorshipUrl)}" target="_blank" rel="noopener">SHA-256 commitment</a> ${hash}</p>\n` : ""}${lean ? `<div class="lean">\n${lean}</div>\n` : ""}</main>
`;
    const path = `${result.code}/`;
    await mkdir(join(out, result.code), { recursive: true });
    await writeFile(
      join(out, result.code, "index.html"),
      page({
        name: `${result.code} ${headline(result.name)}`,
        description: plain(result.name),
        path,
        depth: "../",
        current: result.code,
        data: {
          "@type": "CreativeWork",
          identifier: result.code,
          name: headline(result.name),
          description: plain(result.name),
          url: `${site}/${path}`,
          datePublished: batch.date,
          author: publisher,
          license: licenseUrl,
          isPartOf: website,
        },
        body,
      }),
    );
    pages.push({ path, date: batch.date });
    entries.push({
      code: result.code,
      name: result.name,
      notes: result.notes,
      url: `${site}/${path}`,
      statement: statement
        ? { path: posix(relative(root, statement.seed.path)), line: statement.seed.declLine, declaration: statement.seed.full }
        : null,
    });
  }
  index.push({ code: batch.code, path: batch.path, date: batch.date ?? null, commitment: batch.commitment ?? null, results: entries });
}

let register = "";
for (const batch of order) {
  const batchLink = `<a href="${esc(await repoUrl(batch.path))}" target="_blank" rel="noopener">${batch.code}</a>`;
  register += `<section class="batch" id="${batch.code}">\n<div class="head"><h2>${batchLink}</h2>${batch.date ? `<span class="date">${batch.date}</span>` : ""}</div>\n<ol>\n`;
  for (const r of newest(batch))
    register += `<li id="${r.code}"><a href="${r.code}/"><span class="code">${r.code}</span><span class="title">${words(headline(r.name))}</span></a></li>\n`;
  register += "</ol>\n</section>\n";
}

const remarks = await prose([...before, ...after]);
const body = `<main>
${register}</main>
${remarks ? `<footer>\n${remarks}</footer>\n` : ""}`;
await writeFile(
  join(out, "index.html"),
  page({
    name: title,
    description: order.flatMap((b) => newest(b).map((r) => headline(r.name))).join("; "),
    path: "",
    depth: "",
    data: website,
    body,
  }),
);
await writeFile(
  join(out, "404.html"),
  page({ name: "404", description: "", path: null, depth: "/", body: `<main>\n<div class="head"><h1>404</h1></div>\n</main>\n` }),
);
await writeFile(join(out, "index.json"), `${JSON.stringify({ repository: repo, site: `${site}/`, batches: index }, null, 2)}\n`);

const dated = index.filter((b) => b.date);
const latest = dated.map((b) => b.date).sort().at(-1);
await writeFile(
  join(out, "sitemap.xml"),
  `<?xml version="1.0" encoding="UTF-8"?>
<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">
${[{ path: "", date: latest }, ...pages].map((u) => `<url><loc>${esc(`${site}/${u.path}`)}</loc>${u.date ? `<lastmod>${u.date}</lastmod>` : ""}</url>`).join("\n")}
</urlset>
`,
);
await writeFile(join(out, "robots.txt"), `User-agent: *\nAllow: /\n\nSitemap: ${site}/sitemap.xml\n`);

let llms = `# ${title}\n`;
for (const b of index) {
  llms += `\n## ${b.code}${b.date ? ` (${b.date})` : ""}\n\n`;
  for (const r of b.results) {
    llms += `- [${r.code}](${r.url}): ${plain(r.name)}\n`;
    for (const note of r.notes) llms += `  - ${plain(note)}\n`;
  }
}
await writeFile(join(out, "llms.txt"), llms);

if (dated.length) {
  const stamp = (date) => `${date}T00:00:00Z`;
  const entries = order.filter((b) => b.date).map((b) => index.find((x) => x.code === b.code)).map(
    (b) => `<entry>
<title>${b.code}</title>
<id>${esc(`${repo}/tree/${b.code}`)}</id>
<updated>${stamp(b.date)}</updated>
<link href="${esc(`${repo}/tree/main/${b.path}`)}"/>
<content type="text">${esc(b.results.flatMap((r) => [`${r.code} ${plain(r.name)}`, ...r.notes.map((n) => `  ${plain(n)}`)]).join("\n"))}</content>
</entry>`,
  );
  await writeFile(
    join(out, "feed.xml"),
    `<?xml version="1.0" encoding="utf-8"?>
<feed xmlns="http://www.w3.org/2005/Atom">
<title>${esc(title)}</title>
<id>${esc(repo)}</id>
<updated>${stamp(latest)}</updated>
<link href="${esc(`${site}/`)}"/>
<author><name>${esc(author)}</name></author>
${entries.join("\n")}
</feed>
`,
  );
}

await writeFile(join(out, "style.css"), css);
await copyFile(join(here, "favicon.svg"), join(out, "favicon.svg"));
await copyDir(join(here, "fonts"), join(out, "fonts"));
