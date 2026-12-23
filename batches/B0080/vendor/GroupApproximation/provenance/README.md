# Reused developments and how they were changed

The non-soficity proof is built on two existing Lean developments. Their results are
credited to their authors, not to this project. Both are licensed under Apache-2.0, and
every file taken from them carries a notice of its origin before its `module` line.

| Upstream | Commit | Used for | Here |
|---|---|---|---|
| [openai/ten-proofs](https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6), `NonSoficGroup.lean` | `94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6` | Kun's theorem in partition form, the gap for almost-centralizers, cluster groups, the improvement theorem | `NonSoficSlice/Part1.lean`, `NonSoficSlice/Part2.lean` |
| [SauersML/group-approximation](https://github.com/SauersML/group-approximation/tree/b4cbab68177c23556f0db49f8a45a431729f6e23) | `b4cbab68177c23556f0db49f8a45a431729f6e23` | The theorem of Ershov and Jaikin-Zapirain; sofic amplification and hyperlinearity of sofic groups (model tests only) | `GroupApproximation/` (120 files) |

Upstream was written for Lean 4.32 and does not use Lean's module system. This package
uses Lean 4.35.0 with the Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, and
Palomar requires every file to be a module of at most 10,000 lines. All changes come from
these two requirements. No statement used by this development was changed.

## The slice of openai/ten-proofs

`NonSoficGroup.lean` has 34,440 lines and proves that a certain finitely presented group is
not sofic. This development uses its general theory, not its group. The slice keeps the 434
declarations on which seven root declarations depend:

    exists_uniform_radius_hasAlmostCentralizerImprovement
    almostCentralizerGap_of_expansion
    almostCentralizerClusterGroup
    exists_source_full_finpartition_sequence_of_kazhdan
    nonempty_soficApproximation_of_sofic
    pullbackSoficApproximation
    expandingCentralizerFiniteModelOfImprovement

Steps, all by the scripts in `tools/`:

1. `slice_tenproofs.py` finds the declarations that the roots depend on by matching
   identifiers (an over-approximation), keeps them in their original order with their
   namespaces and sections, and replaces `import Mathlib` by a list of 28 Mathlib modules.
2. `slice_patches.py` holds five patches, applied by the same script. One adjusts an index
   into a `TFAE` list. Four concern Mathlib's reproducing-kernel Hilbert space: Mathlib has
   made its kernel functions private, so the canonical vectors of `OfKernel` are written as
   classes of finitely supported functions, and one lemma about them is proved again.
3. The same script writes the module header (`module`, `public import`, `@[expose] public
   section`).
4. `split_slice.py` cuts the result (10,509 lines) between two top-level namespace blocks
   into `Part1.lean` and `Part2.lean`; `NonSoficSlice.lean` imports both.
5. The release script adds the three-line notice before `module`.

`ten-proofs-slice.json` records the SHA-256 of the upstream file, of the slice before the
cut, and of the two files of this package. Steps 1 to 3 reproduce the slice before the cut
byte for byte:

```sh
TEN_PROOFS_SRC=/path/to/ten-proofs/NonSoficGroup.lean SLICE_MODULE=1 \
  python3 tools/slice_tenproofs.py extract NonSoficSlice.lean \
  exists_uniform_radius_hasAlmostCentralizerImprovement almostCentralizerGap_of_expansion \
  almostCentralizerClusterGroup exists_source_full_finpartition_sequence_of_kazhdan \
  nonempty_soficApproximation_of_sofic pullbackSoficApproximation \
  expandingCentralizerFiniteModelOfImprovement
shasum -a 256 NonSoficSlice.lean   # compare with unsplit_slice_sha256
```

## The files of SauersML/group-approximation

113 files are the import closure of `GroupApproximation/Pestov91/Kazhdan.lean`, which
contains `hasKazhdanPropertyT_of_surjective`: a quotient of ELₙ(A) has property (T) when A is
a finitely generated ring and n ≥ 3. Seven more files of `GroupApproximation/Sofic/` are the
import closure of `SoficAmplification.lean` and `Hyperlinear.lean`; only `ModelTests.lean`
uses them. Each file keeps its upstream path.

Changes:

1. *Module system* (all files): `module`, every `import` made `public`, and
   `@[expose] public section` after the imports (`tools/port_to_module.py`).
2. *Axiom guard* (5 files): the import of `GroupApproximation/Meta/AxiomGuard.lean`, a
   metaprogram that is not part of this package, is removed together with the 42 commands
   `#audit_axioms` and `#audit_closed_axioms` that need it. The axiom audits of this package
   are the `#print axioms` commands of `Audit.lean`, `Solution.lean` and `ModelTests.lean`.
3. *Private declarations* (18 files): `set_option backward.privateInPublic true`, because
   these files use private declarations in public signatures. This is Lean's migration
   option for visibility; it is not an axiom and does not change what is proved.
4. *Compatibility edits* for Lean 4.35.0 and the pinned Mathlib, in 13 files, listed under
   `files_with_compatibility_edits` in `group-approximation-manifest.json`. They change
   proofs, and no statement: finite generation of a subgroup is now reached through
   `Subgroup.fg_iff`, `Subgroup.isMulFG_iff` or `Group.closure_finset_fg` (3 files); four
   enumeration types get an explicit `Fintype` instance where `deriving Fintype` no longer
   works; a call to Mathlib's lemma on the spectrum of commuting normal elements follows
   its new hypotheses (1 file); in four files `simp` calls are replaced or completed
   by explicit steps; one file gets an additional Mathlib import.
5. The release script adds the three-line notice before `module`.

Records:

- `group-approximation-manifest.json`: for each of the 120 files, the SHA-256 of the
  upstream file at the pinned commit and of the file in this package, and the lists of
  files concerned by changes 3 and 4.
- `group-approximation.patch`: the unified diff from each upstream file to the file of this
  package. It is the complete record of changes 1 to 5.
- `compatibility-edits.patch` (219 lines): the part of that diff that is not mechanical,
  namely the diff from the result of changes 1, 2, 3 and 5 to the file of this package.
  This is change 4 and nothing else, and it is the part worth reading.

## Statement files

The shared block of definitions of `Challenge.lean` and `Solution.lean` (`FiniteCarrier`,
`hammingDist`, `IsSoficGroup`, `hsDistSq`, `IsHyperlinearGroup`) is the block of
`Palomar/Pestov91Challenge.lean` in group-approximation without its two definitions about
property (T). The bodies are unchanged; the docstrings are rewritten. `ModelTests.lean`
is adapted from `Palomar/Pestov91ModelTests.lean` and `Palomar/Pestov91Solution.lean` of the
same repository, as its header says.

## How to check this record

Start from a trusted copy of the two upstream repositories at the pinned commits. Check the
upstream hashes in the two JSON files; regenerate the slice with the scripts; apply
`group-approximation.patch` to the upstream files and compare the hashes with
`../SOURCE_SHA256.json`. A manifest copied together with altered sources is not an
independent trust anchor. None of this replaces the build, the axiom audits and the
comparison of statements, which are separate checks; see `../PALOMAR.md`.
