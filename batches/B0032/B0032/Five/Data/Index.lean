module

public import B0032.Five.Data.Tables
public import B0032.Five.Data.Blocks0
public import B0032.Five.Data.Blocks1
public import B0032.Five.Data.Blocks2
public import B0032.Five.Data.Blocks3
public import B0032.Five.Data.Blocks4
public import B0032.Five.Data.Blocks5

@[expose] public section

namespace B0032.Five

def blk (b : ℕ) : ℕ :=
  if b < 104 then if b < 52 then if b < 26 then if b < 13 then if b < 6 then if b < 3 then if b <
    1 then blk0 else if b < 2 then blk1 else blk2 else if b < 4 then blk3 else if b < 5 then blk4
    else blk5 else if b < 9 then if b < 7 then blk6 else if b < 8 then blk7 else blk8 else if b <
    11 then if b < 10 then blk9 else blk10 else if b < 12 then blk11 else blk12 else if b < 19
    then if b < 16 then if b < 14 then blk13 else if b < 15 then blk14 else blk15 else if b < 17
    then blk16 else if b < 18 then blk17 else blk18 else if b < 22 then if b < 20 then blk19 else
    if b < 21 then blk20 else blk21 else if b < 24 then if b < 23 then blk22 else blk23 else if b
    < 25 then blk24 else blk25 else if b < 39 then if b < 32 then if b < 29 then if b < 27 then
    blk26 else if b < 28 then blk27 else blk28 else if b < 30 then blk29 else if b < 31 then blk30
    else blk31 else if b < 35 then if b < 33 then blk32 else if b < 34 then blk33 else blk34 else
    if b < 37 then if b < 36 then blk35 else blk36 else if b < 38 then blk37 else blk38 else if b
    < 45 then if b < 42 then if b < 40 then blk39 else if b < 41 then blk40 else blk41 else if b <
    43 then blk42 else if b < 44 then blk43 else blk44 else if b < 48 then if b < 46 then blk45
    else if b < 47 then blk46 else blk47 else if b < 50 then if b < 49 then blk48 else blk49 else
    if b < 51 then blk50 else blk51 else if b < 78 then if b < 65 then if b < 58 then if b < 55
    then if b < 53 then blk52 else if b < 54 then blk53 else blk54 else if b < 56 then blk55 else
    if b < 57 then blk56 else blk57 else if b < 61 then if b < 59 then blk58 else if b < 60 then
    blk59 else blk60 else if b < 63 then if b < 62 then blk61 else blk62 else if b < 64 then blk63
    else blk64 else if b < 71 then if b < 68 then if b < 66 then blk65 else if b < 67 then blk66
    else blk67 else if b < 69 then blk68 else if b < 70 then blk69 else blk70 else if b < 74 then
    if b < 72 then blk71 else if b < 73 then blk72 else blk73 else if b < 76 then if b < 75 then
    blk74 else blk75 else if b < 77 then blk76 else blk77 else if b < 91 then if b < 84 then if b
    < 81 then if b < 79 then blk78 else if b < 80 then blk79 else blk80 else if b < 82 then blk81
    else if b < 83 then blk82 else blk83 else if b < 87 then if b < 85 then blk84 else if b < 86
    then blk85 else blk86 else if b < 89 then if b < 88 then blk87 else blk88 else if b < 90 then
    blk89 else blk90 else if b < 97 then if b < 94 then if b < 92 then blk91 else if b < 93 then
    blk92 else blk93 else if b < 95 then blk94 else if b < 96 then blk95 else blk96 else if b <
    100 then if b < 98 then blk97 else if b < 99 then blk98 else blk99 else if b < 102 then if b <
    101 then blk100 else blk101 else if b < 103 then blk102 else blk103 else if b < 156 then if b
    < 130 then if b < 117 then if b < 110 then if b < 107 then if b < 105 then blk104 else if b <
    106 then blk105 else blk106 else if b < 108 then blk107 else if b < 109 then blk108 else
    blk109 else if b < 113 then if b < 111 then blk110 else if b < 112 then blk111 else blk112
    else if b < 115 then if b < 114 then blk113 else blk114 else if b < 116 then blk115 else
    blk116 else if b < 123 then if b < 120 then if b < 118 then blk117 else if b < 119 then blk118
    else blk119 else if b < 121 then blk120 else if b < 122 then blk121 else blk122 else if b <
    126 then if b < 124 then blk123 else if b < 125 then blk124 else blk125 else if b < 128 then
    if b < 127 then blk126 else blk127 else if b < 129 then blk128 else blk129 else if b < 143
    then if b < 136 then if b < 133 then if b < 131 then blk130 else if b < 132 then blk131 else
    blk132 else if b < 134 then blk133 else if b < 135 then blk134 else blk135 else if b < 139
    then if b < 137 then blk136 else if b < 138 then blk137 else blk138 else if b < 141 then if b
    < 140 then blk139 else blk140 else if b < 142 then blk141 else blk142 else if b < 149 then if
    b < 146 then if b < 144 then blk143 else if b < 145 then blk144 else blk145 else if b < 147
    then blk146 else if b < 148 then blk147 else blk148 else if b < 152 then if b < 150 then
    blk149 else if b < 151 then blk150 else blk151 else if b < 154 then if b < 153 then blk152
    else blk153 else if b < 155 then blk154 else blk155 else if b < 182 then if b < 169 then if b
    < 162 then if b < 159 then if b < 157 then blk156 else if b < 158 then blk157 else blk158 else
    if b < 160 then blk159 else if b < 161 then blk160 else blk161 else if b < 165 then if b < 163
    then blk162 else if b < 164 then blk163 else blk164 else if b < 167 then if b < 166 then
    blk165 else blk166 else if b < 168 then blk167 else blk168 else if b < 175 then if b < 172
    then if b < 170 then blk169 else if b < 171 then blk170 else blk171 else if b < 173 then
    blk172 else if b < 174 then blk173 else blk174 else if b < 178 then if b < 176 then blk175
    else if b < 177 then blk176 else blk177 else if b < 180 then if b < 179 then blk178 else
    blk179 else if b < 181 then blk180 else blk181 else if b < 195 then if b < 188 then if b < 185
    then if b < 183 then blk182 else if b < 184 then blk183 else blk184 else if b < 186 then
    blk185 else if b < 187 then blk186 else blk187 else if b < 191 then if b < 189 then blk188
    else if b < 190 then blk189 else blk190 else if b < 193 then if b < 192 then blk191 else
    blk192 else if b < 194 then blk193 else blk194 else if b < 201 then if b < 198 then if b < 196
    then blk195 else if b < 197 then blk196 else blk197 else if b < 199 then blk198 else if b <
    200 then blk199 else blk200 else if b < 204 then if b < 202 then blk201 else if b < 203 then
    blk202 else blk203 else if b < 206 then if b < 205 then blk204 else blk205 else if b < 207
    then blk206 else blk207

def off (b : ℕ) : ℕ :=
  if b < 104 then if b < 52 then if b < 26 then if b < 13 then if b < 6 then if b < 3 then if b <
    1 then off0 else if b < 2 then off1 else off2 else if b < 4 then off3 else if b < 5 then off4
    else off5 else if b < 9 then if b < 7 then off6 else if b < 8 then off7 else off8 else if b <
    11 then if b < 10 then off9 else off10 else if b < 12 then off11 else off12 else if b < 19
    then if b < 16 then if b < 14 then off13 else if b < 15 then off14 else off15 else if b < 17
    then off16 else if b < 18 then off17 else off18 else if b < 22 then if b < 20 then off19 else
    if b < 21 then off20 else off21 else if b < 24 then if b < 23 then off22 else off23 else if b
    < 25 then off24 else off25 else if b < 39 then if b < 32 then if b < 29 then if b < 27 then
    off26 else if b < 28 then off27 else off28 else if b < 30 then off29 else if b < 31 then off30
    else off31 else if b < 35 then if b < 33 then off32 else if b < 34 then off33 else off34 else
    if b < 37 then if b < 36 then off35 else off36 else if b < 38 then off37 else off38 else if b
    < 45 then if b < 42 then if b < 40 then off39 else if b < 41 then off40 else off41 else if b <
    43 then off42 else if b < 44 then off43 else off44 else if b < 48 then if b < 46 then off45
    else if b < 47 then off46 else off47 else if b < 50 then if b < 49 then off48 else off49 else
    if b < 51 then off50 else off51 else if b < 78 then if b < 65 then if b < 58 then if b < 55
    then if b < 53 then off52 else if b < 54 then off53 else off54 else if b < 56 then off55 else
    if b < 57 then off56 else off57 else if b < 61 then if b < 59 then off58 else if b < 60 then
    off59 else off60 else if b < 63 then if b < 62 then off61 else off62 else if b < 64 then off63
    else off64 else if b < 71 then if b < 68 then if b < 66 then off65 else if b < 67 then off66
    else off67 else if b < 69 then off68 else if b < 70 then off69 else off70 else if b < 74 then
    if b < 72 then off71 else if b < 73 then off72 else off73 else if b < 76 then if b < 75 then
    off74 else off75 else if b < 77 then off76 else off77 else if b < 91 then if b < 84 then if b
    < 81 then if b < 79 then off78 else if b < 80 then off79 else off80 else if b < 82 then off81
    else if b < 83 then off82 else off83 else if b < 87 then if b < 85 then off84 else if b < 86
    then off85 else off86 else if b < 89 then if b < 88 then off87 else off88 else if b < 90 then
    off89 else off90 else if b < 97 then if b < 94 then if b < 92 then off91 else if b < 93 then
    off92 else off93 else if b < 95 then off94 else if b < 96 then off95 else off96 else if b <
    100 then if b < 98 then off97 else if b < 99 then off98 else off99 else if b < 102 then if b <
    101 then off100 else off101 else if b < 103 then off102 else off103 else if b < 156 then if b
    < 130 then if b < 117 then if b < 110 then if b < 107 then if b < 105 then off104 else if b <
    106 then off105 else off106 else if b < 108 then off107 else if b < 109 then off108 else
    off109 else if b < 113 then if b < 111 then off110 else if b < 112 then off111 else off112
    else if b < 115 then if b < 114 then off113 else off114 else if b < 116 then off115 else
    off116 else if b < 123 then if b < 120 then if b < 118 then off117 else if b < 119 then off118
    else off119 else if b < 121 then off120 else if b < 122 then off121 else off122 else if b <
    126 then if b < 124 then off123 else if b < 125 then off124 else off125 else if b < 128 then
    if b < 127 then off126 else off127 else if b < 129 then off128 else off129 else if b < 143
    then if b < 136 then if b < 133 then if b < 131 then off130 else if b < 132 then off131 else
    off132 else if b < 134 then off133 else if b < 135 then off134 else off135 else if b < 139
    then if b < 137 then off136 else if b < 138 then off137 else off138 else if b < 141 then if b
    < 140 then off139 else off140 else if b < 142 then off141 else off142 else if b < 149 then if
    b < 146 then if b < 144 then off143 else if b < 145 then off144 else off145 else if b < 147
    then off146 else if b < 148 then off147 else off148 else if b < 152 then if b < 150 then
    off149 else if b < 151 then off150 else off151 else if b < 154 then if b < 153 then off152
    else off153 else if b < 155 then off154 else off155 else if b < 182 then if b < 169 then if b
    < 162 then if b < 159 then if b < 157 then off156 else if b < 158 then off157 else off158 else
    if b < 160 then off159 else if b < 161 then off160 else off161 else if b < 165 then if b < 163
    then off162 else if b < 164 then off163 else off164 else if b < 167 then if b < 166 then
    off165 else off166 else if b < 168 then off167 else off168 else if b < 175 then if b < 172
    then if b < 170 then off169 else if b < 171 then off170 else off171 else if b < 173 then
    off172 else if b < 174 then off173 else off174 else if b < 178 then if b < 176 then off175
    else if b < 177 then off176 else off177 else if b < 180 then if b < 179 then off178 else
    off179 else if b < 181 then off180 else off181 else if b < 195 then if b < 188 then if b < 185
    then if b < 183 then off182 else if b < 184 then off183 else off184 else if b < 186 then
    off185 else if b < 187 then off186 else off187 else if b < 191 then if b < 189 then off188
    else if b < 190 then off189 else off190 else if b < 193 then if b < 192 then off191 else
    off192 else if b < 194 then off193 else off194 else if b < 201 then if b < 198 then if b < 196
    then off195 else if b < 197 then off196 else off197 else if b < 199 then off198 else if b <
    200 then off199 else off200 else if b < 204 then if b < 202 then off201 else if b < 203 then
    off202 else off203 else if b < 206 then if b < 205 then off204 else off205 else if b < 207
    then off206 else off207

def stepCount : ℕ := 13249

end B0032.Five
