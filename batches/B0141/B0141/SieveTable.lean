module

public import Mathlib.Data.List.Range
import Mathlib.Tactic.NormNum

@[expose] public section

namespace B0141

def deficitBound (j : ℕ) : ℕ :=
  if j < 360 then
    if j < 180 then
      if j < 90 then
        if j < 45 then
          if j < 22 then
            if j < 11 then
              if j < 5 then
                if j < 2 then
                  if j < 1 then
                    1000000000000000000
                  else
                    999985498633000000
                else
                  if j < 3 then
                    999940620704004719
                  else
                    if j < 4 then
                      999869243376347677
                    else
                      999782459033193697
              else
                if j < 8 then
                  if j < 6 then
                    999682693431222855
                  else
                    if j < 7 then
                      999565012080412218
                    else
                      999423675931091628
                else
                  if j < 9 then
                    999251223344748071
                  else
                    if j < 10 then
                      999041786407477041
                    else
                      998800508539313191
            else
              if j < 16 then
                if j < 13 then
                  if j < 12 then
                    998521544995000476
                  else
                    998208635161090476
                else
                  if j < 14 then
                    997870940901304140
                  else
                    if j < 15 then
                      997492701118230867
                    else
                      997088379749505196
              else
                if j < 19 then
                  if j < 17 then
                    996656686980426779
                  else
                    if j < 18 then
                      996197086835096238
                    else
                      995687071130679673
                else
                  if j < 20 then
                    995170694926591376
                  else
                    if j < 21 then
                      994615440693098307
                    else
                      994019875847646763
          else
            if j < 33 then
              if j < 27 then
                if j < 24 then
                  if j < 23 then
                    993401331233175508
                  else
                    992763886845695898
                else
                  if j < 25 then
                    992071679019849100
                  else
                    if j < 26 then
                      991373978244688473
                    else
                      990638736788468595
              else
                if j < 30 then
                  if j < 28 then
                    989863458074166026
                  else
                    if j < 29 then
                      989056756677772825
                    else
                      988228369855429101
                else
                  if j < 31 then
                    987370361140764080
                  else
                    if j < 32 then
                      986489389290479943
                    else
                      985554765228445366
            else
              if j < 39 then
                if j < 36 then
                  if j < 34 then
                    984597149970953750
                  else
                    if j < 35 then
                      983644788757033588
                    else
                      982612766239157155
                else
                  if j < 37 then
                    981547014563044314
                  else
                    if j < 38 then
                      980492595535111072
                    else
                      979386039809032987
              else
                if j < 42 then
                  if j < 40 then
                    978248643235609170
                  else
                    if j < 41 then
                      977100886522722283
                    else
                      975908735780789367
                else
                  if j < 43 then
                    974636403058908254
                  else
                    if j < 44 then
                      973437668447341625
                    else
                      972129549957350066
        else
          if j < 67 then
            if j < 56 then
              if j < 50 then
                if j < 47 then
                  if j < 46 then
                    970791899723542578
                  else
                    969455443771078344
                else
                  if j < 48 then
                    968103026161428510
                  else
                    if j < 49 then
                      966655340137042016
                    else
                      965220340405411932
              else
                if j < 53 then
                  if j < 51 then
                    963746394284678553
                  else
                    if j < 52 then
                      962278896964002425
                    else
                      960758146077998758
                else
                  if j < 54 then
                    959224557636068105
                  else
                    if j < 55 then
                      957568186905757331
                    else
                      955983921730499773
            else
              if j < 61 then
                if j < 58 then
                  if j < 57 then
                    954295470767887317
                  else
                    952609268203249925
                else
                  if j < 59 then
                    950901965552573047
                  else
                    if j < 60 then
                      949216445220627714
                    else
                      947423275153895924
              else
                if j < 64 then
                  if j < 62 then
                    945635319952555044
                  else
                    if j < 63 then
                      943793933311943993
                    else
                      941863473913035002
                else
                  if j < 65 then
                    940009893822784204
                  else
                    if j < 66 then
                      938077538144939274
                    else
                      936114974262413677
          else
            if j < 78 then
              if j < 72 then
                if j < 69 then
                  if j < 68 then
                    934102090942406296
                  else
                    932168900114795451
                else
                  if j < 70 then
                    930098541501619105
                  else
                    if j < 71 then
                      927994190806042659
                    else
                      925933672424537559
              else
                if j < 75 then
                  if j < 73 then
                    923701265044222348
                  else
                    if j < 74 then
                      921607339001129871
                    else
                      919342915542579158
                else
                  if j < 76 then
                    917174231069387712
                  else
                    if j < 77 then
                      914863444326693644
                    else
                      912567498170013274
            else
              if j < 84 then
                if j < 81 then
                  if j < 79 then
                    910301595565374259
                  else
                    if j < 80 then
                      907995201605216227
                    else
                      905557639412845917
                else
                  if j < 82 then
                    903099883888803222
                  else
                    if j < 83 then
                      900724622198219447
                    else
                      898272265911710694
              else
                if j < 87 then
                  if j < 85 then
                    895647761782775515
                  else
                    if j < 86 then
                      893247939563959770
                    else
                      890712058165506222
                else
                  if j < 88 then
                    888010659519914659
                  else
                    if j < 89 then
                      885433093565696810
                    else
                      882846871766709170
      else
        if j < 135 then
          if j < 112 then
            if j < 101 then
              if j < 95 then
                if j < 92 then
                  if j < 91 then
                    880041680697909072
                  else
                    877439665060971240
                else
                  if j < 93 then
                    874651706655827045
                  else
                    if j < 94 then
                      871861884473961497
                    else
                      869027395833763946
              else
                if j < 98 then
                  if j < 96 then
                    866327943610264942
                  else
                    if j < 97 then
                      863233506063051636
                    else
                      860472361513207520
                else
                  if j < 99 then
                    857449631712673754
                  else
                    if j < 100 then
                      854485494296253851
                    else
                      851551634968110268
            else
              if j < 106 then
                if j < 103 then
                  if j < 102 then
                    848553096541475653
                  else
                    845492899498255153
                else
                  if j < 104 then
                    842367714180888341
                  else
                    if j < 105 then
                      839255757563785069
                    else
                      836089526869500629
              else
                if j < 109 then
                  if j < 107 then
                    833124705175702941
                  else
                    if j < 108 then
                      829914886684152478
                    else
                      826467252336435219
                else
                  if j < 110 then
                    823489377047105893
                  else
                    if j < 111 then
                      820062631290853483
                    else
                      816633768026782930
          else
            if j < 123 then
              if j < 117 then
                if j < 114 then
                  if j < 113 then
                    813378754836081730
                  else
                    810144084060361394
                else
                  if j < 115 then
                    806504027294909193
                  else
                    if j < 116 then
                      803410712830311401
                    else
                      799863592588411537
              else
                if j < 120 then
                  if j < 118 then
                    796402537327200906
                  else
                    if j < 119 then
                      792960628936415182
                    else
                      789498280105800511
                else
                  if j < 121 then
                    785973623335281247
                  else
                    if j < 122 then
                      782208815554520330
                    else
                      778928852826793360
            else
              if j < 129 then
                if j < 126 then
                  if j < 124 then
                    775256552948266986
                  else
                    if j < 125 then
                      771717448116370636
                    else
                      768142636979008782
                else
                  if j < 127 then
                    764240622735629313
                  else
                    if j < 128 then
                      760896550217318880
                    else
                      757167996066032514
              else
                if j < 132 then
                  if j < 130 then
                    753452643087341832
                  else
                    if j < 131 then
                      749677838828793829
                    else
                      746293202666000201
                else
                  if j < 133 then
                    742256489188678377
                  else
                    if j < 134 then
                      738500740750615860
                    else
                      734658511287022437
        else
          if j < 157 then
            if j < 146 then
              if j < 140 then
                if j < 137 then
                  if j < 136 then
                    731109079030287131
                  else
                    727349987015346996
                else
                  if j < 138 then
                    723468113943760906
                  else
                    if j < 139 then
                      719629832333668907
                    else
                      716013911916541365
              else
                if j < 143 then
                  if j < 141 then
                    712047637746595683
                  else
                    if j < 142 then
                      708183523072994173
                    else
                      704316749002037978
                else
                  if j < 144 then
                    700457154449613636
                  else
                    if j < 145 then
                      696433958708509086
                    else
                      692754377251165269
            else
              if j < 151 then
                if j < 148 then
                  if j < 147 then
                    688853707870700797
                  else
                    684689006736215196
                else
                  if j < 149 then
                    680872303442859172
                  else
                    if j < 150 then
                      677055652980902267
                    else
                      673108171981714117
              else
                if j < 154 then
                  if j < 152 then
                    669313289998194941
                  else
                    if j < 153 then
                      665114780975289351
                    else
                      661239949934481405
                else
                  if j < 155 then
                    657178299152907159
                  else
                    if j < 156 then
                      653315895259860633
                    else
                      649455785158064753
          else
            if j < 168 then
              if j < 162 then
                if j < 159 then
                  if j < 158 then
                    645412493147829907
                  else
                    641495730444705399
                else
                  if j < 160 then
                    637648727212770150
                  else
                    if j < 161 then
                      633536331177468538
                    else
                      629704296548215106
              else
                if j < 165 then
                  if j < 163 then
                    625233728245706370
                  else
                    if j < 164 then
                      621539840688241627
                    else
                      617634968491696574
                else
                  if j < 166 then
                    613484451453537335
                  else
                    if j < 167 then
                      609524173488930462
                    else
                      605655448313710613
            else
              if j < 174 then
                if j < 171 then
                  if j < 169 then
                    601419872721259325
                  else
                    if j < 170 then
                      597513330159155939
                    else
                      593713684099242950
                else
                  if j < 172 then
                    589395041938166938
                  else
                    if j < 173 then
                      585623983861002038
                    else
                      581493388620911594
              else
                if j < 177 then
                  if j < 175 then
                    577394524367511260
                  else
                    if j < 176 then
                      573440228073095306
                    else
                      569497793454042925
                else
                  if j < 178 then
                    565581264489762065
                  else
                    if j < 179 then
                      561743566628294271
                    else
                      557683637630305616
    else
      if j < 270 then
        if j < 225 then
          if j < 202 then
            if j < 191 then
              if j < 185 then
                if j < 182 then
                  if j < 181 then
                    553682761392297555
                  else
                    549626853866061171
                else
                  if j < 183 then
                    545793446169673970
                  else
                    if j < 184 then
                      541853696941428794
                    else
                      537897670413552444
              else
                if j < 188 then
                  if j < 186 then
                    533803374641833666
                  else
                    if j < 187 then
                      530038868069980130
                    else
                      525992130373014945
                else
                  if j < 189 then
                    521982903962412647
                  else
                    if j < 190 then
                      518073002791149654
                    else
                      514311250474545910
            else
              if j < 196 then
                if j < 193 then
                  if j < 192 then
                    510246117993963132
                  else
                    506192990702528798
                else
                  if j < 194 then
                    502504727342538941
                  else
                    if j < 195 then
                      498631987478443397
                    else
                      494628670012117077
              else
                if j < 199 then
                  if j < 197 then
                    490585791918144855
                  else
                    if j < 198 then
                      486903793318909093
                    else
                      482874588911578429
                else
                  if j < 200 then
                    479201015061164073
                  else
                    if j < 201 then
                      475400725284068124
                    else
                      471216787809048764
          else
            if j < 213 then
              if j < 207 then
                if j < 204 then
                  if j < 203 then
                    467773208908749912
                  else
                    463824807734478927
                else
                  if j < 205 then
                    460022521757557238
                  else
                    if j < 206 then
                      456283067314907878
                    else
                      452449576778140534
              else
                if j < 210 then
                  if j < 208 then
                    448761464759994856
                  else
                    if j < 209 then
                      444992864198038061
                    else
                      441285214214848607
                else
                  if j < 211 then
                    437391596512826974
                  else
                    if j < 212 then
                      433826846404741951
                    else
                      430278074357308364
            else
              if j < 219 then
                if j < 216 then
                  if j < 214 then
                    426461048903104881
                  else
                    if j < 215 then
                      422929518717837145
                    else
                      419269384753346601
                else
                  if j < 217 then
                    415305372319302938
                  else
                    if j < 218 then
                      411876724413853955
                    else
                      408455215803399955
              else
                if j < 222 then
                  if j < 220 then
                    404648623873398563
                  else
                    if j < 221 then
                      401074034960069419
                    else
                      397490842100119913
                else
                  if j < 223 then
                    393813853606399427
                  else
                    if j < 224 then
                      390586915662198016
                    else
                      387023531973221471
        else
          if j < 247 then
            if j < 236 then
              if j < 230 then
                if j < 227 then
                  if j < 226 then
                    383524290995990137
                  else
                    380036588599099140
                else
                  if j < 228 then
                    376598276012840927
                  else
                    if j < 229 then
                      372648267990221248
                    else
                      369603439529703535
              else
                if j < 233 then
                  if j < 231 then
                    366206918983542765
                  else
                    if j < 232 then
                      362727851933527264
                    else
                      359461688550296728
                else
                  if j < 234 then
                    356242239788568767
                  else
                    if j < 235 then
                      352654889318107573
                    else
                      349166255026439200
            else
              if j < 241 then
                if j < 238 then
                  if j < 237 then
                    345982404114597795
                  else
                    342724367054326567
                else
                  if j < 239 then
                    339443953885360842
                  else
                    if j < 240 then
                      336442205207443753
                    else
                      332998109165959250
              else
                if j < 244 then
                  if j < 242 then
                    329876247471220296
                  else
                    if j < 243 then
                      326442596981448087
                    else
                      323248012909868661
                else
                  if j < 245 then
                    320157040421158674
                  else
                    if j < 246 then
                      316839564129872129
                    else
                      313878293343424844
          else
            if j < 258 then
              if j < 252 then
                if j < 249 then
                  if j < 248 then
                    310788471607688717
                  else
                    307686475234935544
                else
                  if j < 250 then
                    304619164067418096
                  else
                    if j < 251 then
                      301684838960300139
                    else
                      298651700447424210
              else
                if j < 255 then
                  if j < 253 then
                    295307068821171176
                  else
                    if j < 254 then
                      292339729746017616
                    else
                      289555510528630180
                else
                  if j < 256 then
                    286448270248063731
                  else
                    if j < 257 then
                      283594652363772301
                    else
                      280790581077991262
            else
              if j < 264 then
                if j < 261 then
                  if j < 259 then
                    277868882707652143
                  else
                    if j < 260 then
                      275001604075354387
                    else
                      272039504421497291
                else
                  if j < 262 then
                    269241716639950146
                  else
                    if j < 263 then
                      266557846738828065
                    else
                      263712126693502142
              else
                if j < 267 then
                  if j < 265 then
                    260814820503123520
                  else
                    if j < 266 then
                      257947317870984957
                    else
                      255165618007269123
                else
                  if j < 268 then
                    252547103925100124
                  else
                    if j < 269 then
                      249652519850867462
                    else
                      247149065399509224
      else
        if j < 315 then
          if j < 292 then
            if j < 281 then
              if j < 275 then
                if j < 272 then
                  if j < 271 then
                    244462852233434835
                  else
                    241891059763392121
                else
                  if j < 273 then
                    239279696071000000
                  else
                    if j < 274 then
                      236570114194370035
                    else
                      234112178388492844
              else
                if j < 278 then
                  if j < 276 then
                    231616400195752600
                  else
                    if j < 277 then
                      228970767306664385
                    else
                      226586669810022223
                else
                  if j < 279 then
                    224106617939140683
                  else
                    if j < 280 then
                      221322834354603146
                    else
                      219057841497780865
            else
              if j < 286 then
                if j < 283 then
                  if j < 282 then
                    216750001458793944
                  else
                    214239341088843962
                else
                  if j < 284 then
                    211847831394343787
                  else
                    if j < 285 then
                      209301344426177853
                    else
                      206888072256178121
              else
                if j < 289 then
                  if j < 287 then
                    204650807939357156
                  else
                    if j < 288 then
                      202466764188874051
                    else
                      199849696833798343
                else
                  if j < 290 then
                    197558024579393152
                  else
                    if j < 291 then
                      195394226458782890
                    else
                      193202410191461106
          else
            if j < 303 then
              if j < 297 then
                if j < 294 then
                  if j < 293 then
                    190870572987142932
                  else
                    188801877094843197
                else
                  if j < 295 then
                    186400937224747404
                  else
                    if j < 296 then
                      184138412900390723
                    else
                      182099837775115548
              else
                if j < 300 then
                  if j < 298 then
                    179909185838834296
                  else
                    if j < 299 then
                      177764288990065983
                    else
                      175653248468688841
                else
                  if j < 301 then
                    173649032151241073
                  else
                    if j < 302 then
                      171436965764682548
                    else
                      169472841560081999
            else
              if j < 309 then
                if j < 306 then
                  if j < 304 then
                    167505106375867060
                  else
                    if j < 305 then
                      165446215340414158
                    else
                      163491095765405459
                else
                  if j < 307 then
                    161450390797138147
                  else
                    if j < 308 then
                      159642103722596572
                    else
                      157544850363985683
              else
                if j < 312 then
                  if j < 310 then
                    155659168751831184
                  else
                    if j < 311 then
                      153873893254912909
                    else
                      152036635842766578
                else
                  if j < 313 then
                    150073437091257691
                  else
                    if j < 314 then
                      148328252652066404
                    else
                      146429753305409391
        else
          if j < 337 then
            if j < 326 then
              if j < 320 then
                if j < 317 then
                  if j < 316 then
                    144518328899908225
                  else
                    142700002519631774
                else
                  if j < 318 then
                    141022740416478407
                  else
                    if j < 319 then
                      139367363147052180
                    else
                      137589618358006796
              else
                if j < 323 then
                  if j < 321 then
                    135847593785862761
                  else
                    if j < 322 then
                      134212881154504364
                    else
                      132522441180557704
                else
                  if j < 324 then
                    130794316873416725
                  else
                    if j < 325 then
                      128901509131097770
                    else
                      127346326101525471
            else
              if j < 331 then
                if j < 328 then
                  if j < 327 then
                    125842225824268814
                  else
                    124305103900867164
                else
                  if j < 329 then
                    122657169371410631
                  else
                    if j < 330 then
                      121080905808245033
                    else
                      119546218216308496
              else
                if j < 334 then
                  if j < 332 then
                    118105345365876847
                  else
                    if j < 333 then
                      116499440574633877
                    else
                      114920407405921693
                else
                  if j < 335 then
                    113441120391673646
                  else
                    if j < 336 then
                      111964745953068921
                    else
                      110457145352050107
          else
            if j < 348 then
              if j < 342 then
                if j < 339 then
                  if j < 338 then
                    109095391636189183
                  else
                    107654556737806594
                else
                  if j < 340 then
                    106278177156968326
                  else
                    if j < 341 then
                      104914804211797058
                    else
                      103631238843522691
              else
                if j < 345 then
                  if j < 343 then
                    102050367740622131
                  else
                    if j < 344 then
                      100736916128390667
                    else
                      99412054687284740
                else
                  if j < 346 then
                    98005017429440490
                  else
                    if j < 347 then
                      96694170039464785
                    else
                      95440985298706805
            else
              if j < 354 then
                if j < 351 then
                  if j < 349 then
                    94088356521363540
                  else
                    if j < 350 then
                      92930820452456874
                    else
                      91725260953999457
                else
                  if j < 352 then
                    90455340684535270
                  else
                    if j < 353 then
                      89161204844862458
                    else
                      88047267813470163
              else
                if j < 357 then
                  if j < 355 then
                    86867197335689902
                  else
                    if j < 356 then
                      85702404959028754
                    else
                      84515271414012911
                else
                  if j < 358 then
                    83256207364271111
                  else
                    if j < 359 then
                      82202689669230831
                    else
                      81095777483367270
  else
    if j < 540 then
      if j < 450 then
        if j < 405 then
          if j < 382 then
            if j < 371 then
              if j < 365 then
                if j < 362 then
                  if j < 361 then
                    79872106438959856
                  else
                    78764439460775121
                else
                  if j < 363 then
                    77674152147234783
                  else
                    if j < 364 then
                      76553637378221885
                    else
                      75545069154107274
              else
                if j < 368 then
                  if j < 366 then
                    74466661441798780
                  else
                    if j < 367 then
                      73482620956451022
                    else
                      72511108595514729
                else
                  if j < 369 then
                    71465096441858033
                  else
                    if j < 370 then
                      70363156467272005
                    else
                      69448964914244736
            else
              if j < 376 then
                if j < 373 then
                  if j < 372 then
                    68538384696494789
                  else
                    67552964929634983
                else
                  if j < 374 then
                    66586772206050990
                  else
                    if j < 375 then
                      65651747309881554
                    else
                      64710148045794286
              else
                if j < 379 then
                  if j < 377 then
                    63737093333080263
                  else
                    if j < 378 then
                      62885929189209590
                    else
                      62005128380860982
                else
                  if j < 380 then
                    61152048535805021
                  else
                    if j < 381 then
                      60212773054878702
                    else
                      59331305340372541
          else
            if j < 393 then
              if j < 387 then
                if j < 384 then
                  if j < 383 then
                    58470307034055033
                  else
                    57687709275276458
                else
                  if j < 385 then
                    56807664744583376
                  else
                    if j < 386 then
                      55988549363273758
                    else
                      55192278105108421
              else
                if j < 390 then
                  if j < 388 then
                    54392941359449009
                  else
                    if j < 389 then
                      53550011588794791
                    else
                      52746854183043660
                else
                  if j < 391 then
                    52006658257129823
                  else
                    if j < 392 then
                      51235880472001165
                    else
                      50437181246918201
            else
              if j < 399 then
                if j < 396 then
                  if j < 394 then
                    49748802181812578
                  else
                    if j < 395 then
                      48996328499386547
                    else
                      48280556605636806
                else
                  if j < 397 then
                    47496986566331988
                  else
                    if j < 398 then
                      46776135581028018
                    else
                      46140774517386948
              else
                if j < 402 then
                  if j < 400 then
                    45401201246936556
                  else
                    if j < 401 then
                      44740908246914000
                    else
                      44099286154051899
                else
                  if j < 403 then
                    43462183072613106
                  else
                    if j < 404 then
                      42791424851670173
                    else
                      42172092849628872
        else
          if j < 427 then
            if j < 416 then
              if j < 410 then
                if j < 407 then
                  if j < 406 then
                    41506091400550223
                  else
                    40874300394692981
                else
                  if j < 408 then
                    40284555986557000
                  else
                    if j < 409 then
                      39635222137845586
                    else
                      39066063276087368
              else
                if j < 413 then
                  if j < 411 then
                    38480656073295398
                  else
                    if j < 412 then
                      37912434863449411
                    else
                      37299130737847483
                else
                  if j < 414 then
                    36749388106440069
                  else
                    if j < 415 then
                      36171239998589164
                    else
                      35587655658648084
            else
              if j < 421 then
                if j < 418 then
                  if j < 417 then
                    35047429188086200
                  else
                    34563857952340574
                else
                  if j < 419 then
                    34011148575802550
                  else
                    if j < 420 then
                      33512064196169012
                    else
                      32968850888145110
              else
                if j < 424 then
                  if j < 422 then
                    32467443693778936
                  else
                    if j < 423 then
                      31969577373514275
                    else
                      31461269111259831
                else
                  if j < 425 then
                    30984765846981285
                  else
                    if j < 426 then
                      30485754961070905
                    else
                      29963755875125794
          else
            if j < 438 then
              if j < 432 then
                if j < 429 then
                  if j < 428 then
                    29535593378153546
                  else
                    29101842415336203
                else
                  if j < 430 then
                    28618135001128980
                  else
                    if j < 431 then
                      28186647440697231
                    else
                      27758608375934866
              else
                if j < 435 then
                  if j < 433 then
                    27297719977032452
                  else
                    if j < 434 then
                      26873991338725465
                    else
                      26475527981084921
                else
                  if j < 436 then
                    26056127182853381
                  else
                    if j < 437 then
                      25646122656575106
                    else
                      25192409342912809
            else
              if j < 444 then
                if j < 441 then
                  if j < 439 then
                    24812815085819380
                  else
                    if j < 440 then
                      24407484036596595
                    else
                      24023537249997905
                else
                  if j < 442 then
                    23616778804552729
                  else
                    if j < 443 then
                      23221941322951866
                    else
                      22871102787619998
              else
                if j < 447 then
                  if j < 445 then
                    22517592554603230
                  else
                    if j < 446 then
                      22161060634736369
                    else
                      21820724729690232
                else
                  if j < 448 then
                    21481393150493814
                  else
                    if j < 449 then
                      21115617979344860
                    else
                      20766725463480678
      else
        if j < 495 then
          if j < 472 then
            if j < 461 then
              if j < 455 then
                if j < 452 then
                  if j < 451 then
                    20440027612155906
                  else
                    20134480444041749
                else
                  if j < 453 then
                    19790099141968352
                  else
                    if j < 454 then
                      19467815917922032
                    else
                      19158921897619746
              else
                if j < 458 then
                  if j < 456 then
                    18822030953263462
                  else
                    if j < 457 then
                      18468922213236940
                    else
                      18190821331275664
                else
                  if j < 459 then
                    17907961577102023
                  else
                    if j < 460 then
                      17602345046207957
                    else
                      17314947354095788
            else
              if j < 466 then
                if j < 463 then
                  if j < 462 then
                    17041832643494284
                  else
                    16743749330315579
                else
                  if j < 464 then
                    16487247977033477
                  else
                    if j < 465 then
                      16230123461928949
                    else
                      15952904547425669
              else
                if j < 469 then
                  if j < 467 then
                    15689600575008224
                  else
                    if j < 468 then
                      15449177304155440
                    else
                      15182706172322088
                else
                  if j < 470 then
                    14934939117502915
                  else
                    if j < 471 then
                      14669347792006985
                    else
                      14448897755275894
          else
            if j < 483 then
              if j < 477 then
                if j < 474 then
                  if j < 473 then
                    14199322210936014
                  else
                    13963066706113851
                else
                  if j < 475 then
                    13736779478058826
                  else
                    if j < 476 then
                      13513176447201535
                    else
                      13273388220775072
              else
                if j < 480 then
                  if j < 478 then
                    13060252209094726
                  else
                    if j < 479 then
                      12830409236525882
                    else
                      12614158927065140
                else
                  if j < 481 then
                    12384259540350026
                  else
                    if j < 482 then
                      12205388290590261
                    else
                      11992926703525099
            else
              if j < 489 then
                if j < 486 then
                  if j < 484 then
                    11786521144925893
                  else
                    if j < 485 then
                      11580568905232834
                    else
                      11396406392251014
                else
                  if j < 487 then
                    11173909918490117
                  else
                    if j < 488 then
                      10997833114913243
                    else
                      10808442355108039
              else
                if j < 492 then
                  if j < 490 then
                    10633091670771950
                  else
                    if j < 491 then
                      10441667334533335
                    else
                      10278040178016613
                else
                  if j < 493 then
                    10087393914348101
                  else
                    if j < 494 then
                      9924933069173168
                    else
                      9743757702654058
        else
          if j < 517 then
            if j < 506 then
              if j < 500 then
                if j < 497 then
                  if j < 496 then
                    9559436832531717
                  else
                    9393414411484766
                else
                  if j < 498 then
                    9234766706760261
                  else
                    if j < 499 then
                      9082937379629000
                    else
                      8930659870945846
              else
                if j < 503 then
                  if j < 501 then
                    8782882376148951
                  else
                    if j < 502 then
                      8036802710910714
                    else
                      7370328596870508
                else
                  if j < 504 then
                    6747230523485299
                  else
                    if j < 505 then
                      6178719427945221
                    else
                      5652783809209719
            else
              if j < 511 then
                if j < 508 then
                  if j < 507 then
                    5178835839920954
                  else
                    4737659506460010
                else
                  if j < 509 then
                    4306332401139442
                  else
                    if j < 510 then
                      3947250791480167
                    else
                      3608114838599993
              else
                if j < 514 then
                  if j < 512 then
                    3287889291359199
                  else
                    if j < 513 then
                      3005916529000012
                    else
                      2751511402111487
                else
                  if j < 515 then
                    2495580220356652
                  else
                    if j < 516 then
                      2277063230216584
                    else
                      2088399745312125
          else
            if j < 528 then
              if j < 522 then
                if j < 519 then
                  if j < 518 then
                    1905071359656323
                  else
                    1739199204068390
                else
                  if j < 520 then
                    1588394241971439
                  else
                    if j < 521 then
                      1434522150525138
                    else
                      1305588783676240
              else
                if j < 525 then
                  if j < 523 then
                    1186305097034679
                  else
                    if j < 524 then
                      1081290609355625
                    else
                      987427428850767
                else
                  if j < 526 then
                    897967621156955
                  else
                    if j < 527 then
                      812697768535307
                    else
                      739612659483577
            else
              if j < 534 then
                if j < 531 then
                  if j < 529 then
                    672490104422699
                  else
                    if j < 530 then
                      613550381200102
                    else
                      554974093146519
                else
                  if j < 532 then
                    506830287189169
                  else
                    if j < 533 then
                      459558775353075
                    else
                      414975603299176
              else
                if j < 537 then
                  if j < 535 then
                    378968359762760
                  else
                    if j < 536 then
                      345742863115150
                    else
                      315764439060305
                else
                  if j < 538 then
                    288500798401086
                  else
                    if j < 539 then
                      262511013136161
                    else
                      240680643807218
    else
      if j < 630 then
        if j < 585 then
          if j < 562 then
            if j < 551 then
              if j < 545 then
                if j < 542 then
                  if j < 541 then
                    219975308609520
                  else
                    200464753879978
                else
                  if j < 543 then
                    183097830487689
                  else
                    if j < 544 then
                      168429912799527
                    else
                      153686958284328
              else
                if j < 548 then
                  if j < 546 then
                    141783701862081
                  else
                    if j < 547 then
                      130467709734163
                    else
                      118875004943276
                else
                  if j < 549 then
                    109999092480526
                  else
                    if j < 550 then
                      102089491018531
                    else
                      94692047607078
            else
              if j < 556 then
                if j < 553 then
                  if j < 552 then
                    88322501132070
                  else
                    81876352104040
                else
                  if j < 554 then
                    76511448603950
                  else
                    if j < 555 then
                      71640513107938
                    else
                      67485712694609
              else
                if j < 559 then
                  if j < 557 then
                    63756611670068
                  else
                    if j < 558 then
                      60145356897279
                    else
                      57073571384695
                else
                  if j < 560 then
                    54327264680249
                  else
                    if j < 561 then
                      51706415444168
                    else
                      49354967710025
          else
            if j < 573 then
              if j < 567 then
                if j < 564 then
                  if j < 563 then
                    46983812759623
                  else
                    45252224163528
                else
                  if j < 565 then
                    43640470189196
                  else
                    if j < 566 then
                      42250185699368
                    else
                      40940419002903
              else
                if j < 570 then
                  if j < 568 then
                    39777772740093
                  else
                    if j < 569 then
                      38676012127326
                    else
                      37760090034709
                else
                  if j < 571 then
                    36931551132444
                  else
                    if j < 572 then
                      36142489173241
                    else
                      35462012516513
            else
              if j < 579 then
                if j < 576 then
                  if j < 574 then
                    34813001217472
                  else
                    if j < 575 then
                      34300190048472
                    else
                      33845688575409
                else
                  if j < 577 then
                    33434316935167
                  else
                    if j < 578 then
                      33061589179493
                    else
                      32734123908557
              else
                if j < 582 then
                  if j < 580 then
                    32433621851911
                  else
                    if j < 581 then
                      32167195413593
                    else
                      31924203219420
                else
                  if j < 583 then
                    31706853404364
                  else
                    if j < 584 then
                      31523845250724
                    else
                      31352279957132
        else
          if j < 607 then
            if j < 596 then
              if j < 590 then
                if j < 587 then
                  if j < 586 then
                    31205766827834
                  else
                    31068518592106
                else
                  if j < 588 then
                    30949975772948
                  else
                    if j < 589 then
                      30838109456936
                    else
                      30745688666611
              else
                if j < 593 then
                  if j < 591 then
                    30657449857154
                  else
                    if j < 592 then
                      30583784084363
                    else
                      30512949520020
                else
                  if j < 594 then
                    30454543262751
                  else
                    if j < 595 then
                      30399527666675
                    else
                      30355106321134
            else
              if j < 601 then
                if j < 598 then
                  if j < 597 then
                    30309241763941
                  else
                    30274939158732
                else
                  if j < 599 then
                    30238202124287
                  else
                    if j < 600 then
                      30211564206152
                    else
                      30186587828404
              else
                if j < 604 then
                  if j < 602 then
                    30165513937704
                  else
                    if j < 603 then
                      30146445038834
                    else
                      30129626003870
                else
                  if j < 605 then
                    30113810499245
                  else
                    if j < 606 then
                      30100985413399
                    else
                      30088983389096
          else
            if j < 618 then
              if j < 612 then
                if j < 609 then
                  if j < 608 then
                    30078605412861
                  else
                    30069082122425
                else
                  if j < 610 then
                    30060798606400
                  else
                    if j < 611 then
                      30053393644780
                    else
                      30047276876761
              else
                if j < 615 then
                  if j < 613 then
                    30041489127931
                  else
                    if j < 614 then
                      30036498832817
                    else
                      30032023166569
                else
                  if j < 616 then
                    30028356291130
                  else
                    if j < 617 then
                      30024553058330
                    else
                      30021749736203
            else
              if j < 624 then
                if j < 621 then
                  if j < 619 then
                    30019089729096
                  else
                    if j < 620 then
                      30016833848839
                    else
                      30014744313612
                else
                  if j < 622 then
                    30013036034568
                  else
                    if j < 623 then
                      30011482040014
                    else
                      30010128000000
              else
                if j < 627 then
                  if j < 625 then
                    30008915000000
                  else
                    if j < 626 then
                      30007863000000
                    else
                      30006903000000
                else
                  if j < 628 then
                    30005995000000
                  else
                    if j < 629 then
                      30005238000000
                    else
                      30004617000000
      else
        if j < 675 then
          if j < 652 then
            if j < 641 then
              if j < 635 then
                if j < 632 then
                  if j < 631 then
                    30004057000000
                  else
                    30003587000000
                else
                  if j < 633 then
                    30003155000000
                  else
                    if j < 634 then
                      30002785000000
                    else
                      30002447000000
              else
                if j < 638 then
                  if j < 636 then
                    30002155000000
                  else
                    if j < 637 then
                      30001896000000
                    else
                      30001683000000
                else
                  if j < 639 then
                    30001487000000
                  else
                    if j < 640 then
                      30001320000000
                    else
                      30001155000000
            else
              if j < 646 then
                if j < 643 then
                  if j < 642 then
                    30001028000000
                  else
                    30000912000000
                else
                  if j < 644 then
                    30000810000000
                  else
                    if j < 645 then
                      30000722000000
                    else
                      30000634000000
              else
                if j < 649 then
                  if j < 647 then
                    30000568000000
                  else
                    if j < 648 then
                      30000505000000
                    else
                      30000455000000
                else
                  if j < 650 then
                    30000411000000
                  else
                    if j < 651 then
                      30000372000000
                    else
                      30000338000000
          else
            if j < 663 then
              if j < 657 then
                if j < 654 then
                  if j < 653 then
                    30000308000000
                  else
                    30000281000000
                else
                  if j < 655 then
                    30000258000000
                  else
                    if j < 656 then
                      30000238000000
                    else
                      30000221000000
              else
                if j < 660 then
                  if j < 658 then
                    30000206000000
                  else
                    if j < 659 then
                      30000193000000
                    else
                      30000180000000
                else
                  if j < 661 then
                    30000170000000
                  else
                    if j < 662 then
                      30000161000000
                    else
                      30000153000000
            else
              if j < 669 then
                if j < 666 then
                  if j < 664 then
                    30000146000000
                  else
                    if j < 665 then
                      30000140000000
                    else
                      30000135000000
                else
                  if j < 667 then
                    30000130000000
                  else
                    if j < 668 then
                      30000126000000
                    else
                      30000123000000
              else
                if j < 672 then
                  if j < 670 then
                    30000120000000
                  else
                    if j < 671 then
                      30000118000000
                    else
                      30000116000000
                else
                  if j < 673 then
                    30000114000000
                  else
                    if j < 674 then
                      30000112000000
                    else
                      30000110000000
        else
          if j < 698 then
            if j < 686 then
              if j < 680 then
                if j < 677 then
                  if j < 676 then
                    30000109000000
                  else
                    30000108000000
                else
                  if j < 678 then
                    30000107000000
                  else
                    if j < 679 then
                      30000106000000
                    else
                      30000105000000
              else
                if j < 683 then
                  if j < 681 then
                    30000105000000
                  else
                    if j < 682 then
                      30000104000000
                    else
                      30000104000000
                else
                  if j < 684 then
                    30000103000000
                  else
                    if j < 685 then
                      30000103000000
                    else
                      30000103000000
            else
              if j < 692 then
                if j < 689 then
                  if j < 687 then
                    30000102000000
                  else
                    if j < 688 then
                      30000102000000
                    else
                      30000102000000
                else
                  if j < 690 then
                    30000102000000
                  else
                    if j < 691 then
                      30000102000000
                    else
                      30000101000000
              else
                if j < 695 then
                  if j < 693 then
                    30000101000000
                  else
                    if j < 694 then
                      30000101000000
                    else
                      30000101000000
                else
                  if j < 696 then
                    30000101000000
                  else
                    if j < 697 then
                      30000101000000
                    else
                      30000101000000
          else
            if j < 709 then
              if j < 703 then
                if j < 700 then
                  if j < 699 then
                    30000101000000
                  else
                    30000101000000
                else
                  if j < 701 then
                    30000101000000
                  else
                    if j < 702 then
                      30000101000000
                    else
                      30000101000000
              else
                if j < 706 then
                  if j < 704 then
                    30000101000000
                  else
                    if j < 705 then
                      30000101000000
                    else
                      30000101000000
                else
                  if j < 707 then
                    30000101000000
                  else
                    if j < 708 then
                      30000101000000
                    else
                      30000101000000
            else
              if j < 715 then
                if j < 712 then
                  if j < 710 then
                    30000101000000
                  else
                    if j < 711 then
                      30000101000000
                    else
                      30000101000000
                else
                  if j < 713 then
                    30000101000000
                  else
                    if j < 714 then
                      30000101000000
                    else
                      30000101000000
              else
                if j < 718 then
                  if j < 716 then
                    30000101000000
                  else
                    if j < 717 then
                      30000101000000
                    else
                      30000101000000
                else
                  if j < 719 then
                    30000101000000
                  else
                    if j < 720 then
                      30000101000000
                    else
                      30000101000000

def scaledComparisonVector (j : ℕ) : ℕ :=
  if j < 360 then
    if j < 180 then
      if j < 90 then
        if j < 45 then
          if j < 22 then
            if j < 11 then
              if j < 5 then
                if j < 2 then
                  if j < 1 then
                    0
                  else
                    100000000
                else
                  if j < 3 then
                    151004719
                  else
                    if j < 4 then
                      326347677
                    else
                      512193697
              else
                if j < 8 then
                  if j < 6 then
                    682222855
                  else
                    if j < 7 then
                      847412218
                    else
                      1041091628
                else
                  if j < 9 then
                    1301748071
                  else
                    if j < 10 then
                      1656477041
                    else
                      2092313191
            else
              if j < 16 then
                if j < 13 then
                  if j < 12 then
                    2614000476
                  else
                    3197090476
                else
                  if j < 14 then
                    3817304140
                  else
                    if j < 15 then
                      4508230867
                    else
                      5228505196
              else
                if j < 19 then
                  if j < 17 then
                    5992426779
                  else
                    if j < 18 then
                      6794096238
                    else
                      7694679673
                else
                  if j < 20 then
                    8595591376
                  else
                    if j < 21 then
                      9555098307
                    else
                      10590646763
          else
            if j < 33 then
              if j < 27 then
                if j < 24 then
                  if j < 23 then
                    11671175508
                  else
                    12765695898
                else
                  if j < 25 then
                    13972849100
                  else
                    if j < 26 then
                      15174688473
                    else
                      16437468595
              else
                if j < 30 then
                  if j < 28 then
                    17781166026
                  else
                    if j < 29 then
                      19174772825
                    else
                      20607429101
                else
                  if j < 31 then
                    22079764080
                  else
                    if j < 32 then
                      23602479943
                    else
                      25208445366
            else
              if j < 39 then
                if j < 36 then
                  if j < 34 then
                    26863953750
                  else
                    if j < 35 then
                      28480033588
                    else
                      30266157155
                else
                  if j < 37 then
                    32103044314
                  else
                    if j < 38 then
                      33916111072
                    else
                      35823032987
              else
                if j < 42 then
                  if j < 40 then
                    37760609170
                  else
                    if j < 41 then
                      39730722283
                    else
                      41790789367
                else
                  if j < 43 then
                    43974908254
                  else
                    if j < 44 then
                      46037341625
                    else
                      48270350066
        else
          if j < 67 then
            if j < 56 then
              if j < 50 then
                if j < 47 then
                  if j < 46 then
                    50545542578
                  else
                    52850078344
                else
                  if j < 48 then
                    55151428510
                  else
                    if j < 49 then
                      57636042016
                    else
                      60120411932
              else
                if j < 53 then
                  if j < 51 then
                    62643678553
                  else
                    if j < 52 then
                      65117002425
                    else
                      67718998758
                else
                  if j < 54 then
                    70355068105
                  else
                    if j < 55 then
                      73191757331
                    else
                      75900499773
            else
              if j < 61 then
                if j < 58 then
                  if j < 57 then
                    78795887317
                  else
                    81678249925
                else
                  if j < 59 then
                    84603573047
                  else
                    if j < 60 then
                      87451627714
                    else
                      90515895924
              else
                if j < 64 then
                  if j < 62 then
                    93573555044
                  else
                    if j < 63 then
                      96745943993
                    else
                      100041035002
                else
                  if j < 65 then
                    103195784204
                  else
                    if j < 66 then
                      106468939274
                    else
                      109834413677
          else
            if j < 78 then
              if j < 72 then
                if j < 69 then
                  if j < 68 then
                    113338406296
                  else
                    116565795451
                else
                  if j < 70 then
                    120103619105
                  else
                    if j < 71 then
                      123718042659
                    else
                      127200537559
              else
                if j < 75 then
                  if j < 73 then
                    131077222348
                  else
                    if j < 74 then
                      134632129871
                    else
                      138503579158
                else
                  if j < 76 then
                    142173387712
                  else
                    if j < 77 then
                      146142693644
                    else
                      150055013274
            else
              if j < 84 then
                if j < 81 then
                  if j < 79 then
                    153859374259
                  else
                    if j < 80 then
                      157838216227
                    else
                      161992845917
                else
                  if j < 82 then
                    166165803222
                  else
                    if j < 83 then
                      170256219447
                    else
                      174400710694
              else
                if j < 87 then
                  if j < 85 then
                    178858775515
                  else
                    if j < 86 then
                      182961959770
                    else
                      187324506222
                else
                  if j < 88 then
                    191944914659
                  else
                    if j < 89 then
                      196290696810
                    else
                      200691709170
      else
        if j < 135 then
          if j < 112 then
            if j < 101 then
              if j < 95 then
                if j < 92 then
                  if j < 91 then
                    205445909072
                  else
                    209838971240
                else
                  if j < 93 then
                    214636827045
                  else
                    if j < 94 then
                      219409961497
                    else
                      224274763946
              else
                if j < 98 then
                  if j < 96 then
                    228818264942
                  else
                    if j < 97 then
                      234114051636
                    else
                      238829207520
                else
                  if j < 99 then
                    244066673754
                  else
                    if j < 100 then
                      249045253851
                    else
                      254012110268
            else
              if j < 106 then
                if j < 103 then
                  if j < 102 then
                    259127475653
                  else
                    264313255153
                else
                  if j < 104 then
                    269665888341
                  else
                    if j < 105 then
                      274953785069
                    else
                      280348500629
              else
                if j < 109 then
                  if j < 107 then
                    285404702941
                  else
                    if j < 108 then
                      290808152478
                    else
                      296695435219
                else
                  if j < 110 then
                    301642105893
                  else
                    if j < 111 then
                      307579853483
                    else
                      313492782930
          else
            if j < 123 then
              if j < 117 then
                if j < 114 then
                  if j < 113 then
                    318921081730
                  else
                    324403361394
                else
                  if j < 115 then
                    330608909193
                  else
                    if j < 116 then
                      335731311401
                    else
                      341723411537
              else
                if j < 120 then
                  if j < 118 then
                    347549200906
                  else
                    if j < 119 then
                      353406415182
                    else
                      359191800511
                else
                  if j < 121 then
                    365096281247
                  else
                    if j < 122 then
                      371476520330
                    else
                      376954793360
            else
              if j < 129 then
                if j < 126 then
                  if j < 124 then
                    383094266986
                  else
                    if j < 125 then
                      388990370636
                    else
                      394964008782
                else
                  if j < 127 then
                    401507629313
                  else
                    if j < 128 then
                      407017318880
                    else
                      413212032514
              else
                if j < 132 then
                  if j < 130 then
                    419379341832
                  else
                    if j < 131 then
                      425565793829
                    else
                      431094000201
                else
                  if j < 133 then
                    437815678377
                  else
                    if j < 134 then
                      443958615860
                    else
                      450373022437
        else
          if j < 157 then
            if j < 146 then
              if j < 140 then
                if j < 137 then
                  if j < 136 then
                    455911287131
                  else
                    462108346996
                else
                  if j < 138 then
                    468485760906
                  else
                    if j < 139 then
                      474714668907
                    else
                      480452541365
              else
                if j < 143 then
                  if j < 141 then
                    486936595683
                  else
                    if j < 142 then
                      493179994173
                    else
                      499362037978
                else
                  if j < 144 then
                    505564613636
                  else
                    if j < 145 then
                      512031509086
                    else
                      517893165269
            else
              if j < 151 then
                if j < 148 then
                  if j < 147 then
                    524089700797
                  else
                    530851215196
                else
                  if j < 149 then
                    536777859172
                  else
                    if j < 150 then
                      542760902267
                    else
                      548964714117
              else
                if j < 154 then
                  if j < 152 then
                    554783194941
                  else
                    if j < 153 then
                      561590289351
                    else
                      567389481405
                else
                  if j < 155 then
                    573842907159
                  else
                    if j < 156 then
                      579859860633
                    else
                      585687064753
          else
            if j < 168 then
              if j < 162 then
                if j < 159 then
                  if j < 158 then
                    592112829907
                  else
                    597867705399
                else
                  if j < 160 then
                    603741770150
                  else
                    if j < 161 then
                      609880468538
                    else
                      615710215106
              else
                if j < 165 then
                  if j < 163 then
                    622799706370
                  else
                    if j < 164 then
                      628303241627
                    else
                      633931696574
                else
                  if j < 166 then
                    640193537335
                  else
                    if j < 167 then
                      646147930462
                    else
                      651605710613
            else
              if j < 174 then
                if j < 171 then
                  if j < 169 then
                    657907259325
                  else
                    if j < 170 then
                      663702155939
                    else
                      669195242950
                else
                  if j < 172 then
                    675697166938
                  else
                    if j < 173 then
                      681024002038
                    else
                      686925911594
              else
                if j < 177 then
                  if j < 175 then
                    692820511260
                  else
                    if j < 176 then
                      698657095306
                    else
                      704019042925
                else
                  if j < 178 then
                    709565762065
                  else
                    if j < 179 then
                      714964294271
                    else
                      720663305616
    else
      if j < 270 then
        if j < 225 then
          if j < 202 then
            if j < 191 then
              if j < 185 then
                if j < 182 then
                  if j < 181 then
                    725907297555
                  else
                    731876061171
                else
                  if j < 183 then
                    736906673970
                  else
                    if j < 184 then
                      742336428794
                    else
                      747742552444
              else
                if j < 188 then
                  if j < 186 then
                    753180833666
                  else
                    if j < 187 then
                      758213980130
                    else
                      763863014945
                else
                  if j < 189 then
                    769078412647
                  else
                    if j < 190 then
                      774216149654
                    else
                      779032545910
            else
              if j < 196 then
                if j < 193 then
                  if j < 192 then
                    784381963132
                  else
                    789661528798
                else
                  if j < 194 then
                    794597538941
                  else
                    if j < 195 then
                      799129443397
                    else
                      804304117077
              else
                if j < 199 then
                  if j < 197 then
                    809573144855
                  else
                    if j < 198 then
                      814017909093
                    else
                      818997578429
                else
                  if j < 200 then
                    823492164073
                  else
                    if j < 201 then
                      828005068124
                    else
                      833545048764
          else
            if j < 213 then
              if j < 207 then
                if j < 204 then
                  if j < 203 then
                    837142749912
                  else
                    841762478927
                else
                  if j < 205 then
                    846428557238
                  else
                    if j < 206 then
                      850755907878
                    else
                      855209140534
              else
                if j < 210 then
                  if j < 208 then
                    859393994856
                  else
                    if j < 209 then
                      863389038061
                    else
                      867796848607
                else
                  if j < 211 then
                    872085826974
                  else
                    if j < 212 then
                      876231741951
                    else
                      879650308364
            else
              if j < 219 then
                if j < 216 then
                  if j < 214 then
                    883687104881
                  else
                    if j < 215 then
                      887518837145
                    else
                      891435346601
                else
                  if j < 217 then
                    895564302938
                  else
                    if j < 218 then
                      898967853955
                    else
                      902124399955
              else
                if j < 222 then
                  if j < 220 then
                    906064398563
                  else
                    if j < 221 then
                      909731069419
                    else
                      913019119913
                else
                  if j < 223 then
                    916674399427
                  else
                    if j < 224 then
                      919806198016
                    else
                      922622221471
        else
          if j < 247 then
            if j < 236 then
              if j < 230 then
                if j < 227 then
                  if j < 226 then
                    925904990137
                  else
                    929106099140
                else
                  if j < 228 then
                    932153840927
                  else
                    if j < 229 then
                      935689221248
                    else
                      938329703535
              else
                if j < 233 then
                  if j < 231 then
                    941049542765
                  else
                    if j < 232 then
                      943775527264
                    else
                      946306296728
                else
                  if j < 234 then
                    948912568767
                  else
                    if j < 235 then
                      951636107573
                    else
                      954552439200
            else
              if j < 241 then
                if j < 238 then
                  if j < 237 then
                    956638597795
                  else
                    959192326567
                else
                  if j < 239 then
                    961263360842
                  else
                    if j < 240 then
                      963310443753
                    else
                      965605959250
              else
                if j < 244 then
                  if j < 242 then
                    967835220296
                  else
                    if j < 243 then
                      969872448087
                    else
                      972268868661
                else
                  if j < 245 then
                    973839158674
                  else
                    if j < 246 then
                      975937872129
                    else
                      977319424844
          else
            if j < 258 then
              if j < 252 then
                if j < 249 then
                  if j < 248 then
                    979128688717
                  else
                    980846935544
                else
                  if j < 250 then
                    982243418096
                  else
                    if j < 251 then
                      983750300139
                    else
                      985102424210
              else
                if j < 255 then
                  if j < 253 then
                    986590171176
                  else
                    if j < 254 then
                      988255017616
                    else
                      989310630180
                else
                  if j < 256 then
                    990363063731
                  else
                    if j < 257 then
                      991544772301
                    else
                      992555991262
            else
              if j < 264 then
                if j < 261 then
                  if j < 259 then
                    993401652143
                  else
                    if j < 260 then
                      994377354387
                    else
                      995235497291
                else
                  if j < 262 then
                    995876950146
                  else
                    if j < 263 then
                      996568828065
                    else
                      996949502142
              else
                if j < 267 then
                  if j < 265 then
                    997712123520
                  else
                    if j < 266 then
                      998456984957
                    else
                      998974269123
                else
                  if j < 268 then
                    999243100124
                  else
                    if j < 269 then
                      999702867462
                    else
                      999835509224
      else
        if j < 315 then
          if j < 292 then
            if j < 281 then
              if j < 275 then
                if j < 272 then
                  if j < 271 then
                    999840434835
                  else
                    999844392121
                else
                  if j < 273 then
                    1000000000000
                  else
                    if j < 274 then
                      999912370035
                    else
                      999876492844
              else
                if j < 278 then
                  if j < 276 then
                    999476752600
                  else
                    if j < 277 then
                      999293664385
                    else
                      999250022223
                else
                  if j < 279 then
                    998661140683
                  else
                    if j < 280 then
                      998474603146
                    else
                      997808780865
            else
              if j < 286 then
                if j < 283 then
                  if j < 282 then
                    997288793944
                  else
                    996639843962
                else
                  if j < 284 then
                    996149343787
                  else
                    if j < 285 then
                      995545177853
                    else
                      994746178121
              else
                if j < 289 then
                  if j < 287 then
                    993878357156
                  else
                    if j < 288 then
                      992995874051
                    else
                      992027798343
                else
                  if j < 290 then
                    991481393152
                  else
                    if j < 291 then
                      990210782890
                    else
                      989086461106
          else
            if j < 303 then
              if j < 297 then
                if j < 294 then
                  if j < 293 then
                    988148142932
                  else
                    986616843197
                else
                  if j < 295 then
                    985523747404
                  else
                    if j < 296 then
                      984363390723
                    else
                      983010115548
              else
                if j < 300 then
                  if j < 298 then
                    981098834296
                  else
                    if j < 299 then
                      980128065983
                    else
                      978145688841
                else
                  if j < 301 then
                    976831241073
                  else
                    if j < 302 then
                      975300682548
                    else
                      973520081999
            else
              if j < 309 then
                if j < 306 then
                  if j < 304 then
                    971717867060
                  else
                    if j < 305 then
                      969791414158
                    else
                      967865405459
                else
                  if j < 307 then
                    966004138147
                  else
                    if j < 308 then
                      964324596572
                    else
                      962231985683
              else
                if j < 312 then
                  if j < 310 then
                    959894831184
                  else
                    if j < 311 then
                      958062912909
                    else
                      955976766578
                else
                  if j < 313 then
                    953538257691
                  else
                    if j < 314 then
                      951409066404
                    else
                      949219409391
        else
          if j < 337 then
            if j < 326 then
              if j < 320 then
                if j < 317 then
                  if j < 316 then
                    946429908225
                  else
                    944684631774
                else
                  if j < 318 then
                    941983478407
                  else
                    if j < 319 then
                      939718052180
                    else
                      937171006796
              else
                if j < 323 then
                  if j < 321 then
                    934263862761
                  else
                    if j < 322 then
                      931772504364
                    else
                      929127557704
                else
                  if j < 324 then
                    926737416725
                  else
                    if j < 325 then
                      923720097770
                    else
                      921075525471
            else
              if j < 331 then
                if j < 328 then
                  if j < 327 then
                    918664268814
                  else
                    915476867164
                else
                  if j < 329 then
                    912879410631
                  else
                    if j < 330 then
                      909562245033
                    else
                      906732308496
              else
                if j < 334 then
                  if j < 332 then
                    904180876847
                  else
                    if j < 333 then
                      901043633877
                    else
                      897564921693
                else
                  if j < 335 then
                    894712673646
                  else
                    if j < 336 then
                      891777068921
                    else
                      888194050107
          else
            if j < 348 then
              if j < 342 then
                if j < 339 then
                  if j < 338 then
                    885498189183
                  else
                    882244806594
                else
                  if j < 340 then
                    878885968326
                  else
                    if j < 341 then
                      875722797058
                    else
                      872287522691
              else
                if j < 345 then
                  if j < 343 then
                    868717622131
                  else
                    if j < 344 then
                      865775390667
                    else
                      862509284740
                else
                  if j < 346 then
                    858845440490
                  else
                    if j < 347 then
                      855504464785
                    else
                      852502706805
            else
              if j < 354 then
                if j < 351 then
                  if j < 349 then
                    848206363540
                  else
                    if j < 350 then
                      845342456874
                    else
                      841643999457
                else
                  if j < 352 then
                    837652535270
                  else
                    if j < 353 then
                      834130862458
                    else
                      830656470163
              else
                if j < 357 then
                  if j < 355 then
                    827046689902
                  else
                    if j < 356 then
                      823555028754
                    else
                      820123012911
                else
                  if j < 358 then
                    815857271111
                  else
                    if j < 359 then
                      812413230831
                    else
                      809076367270
  else
    if j < 540 then
      if j < 450 then
        if j < 405 then
          if j < 382 then
            if j < 371 then
              if j < 365 then
                if j < 362 then
                  if j < 361 then
                    804589959856
                  else
                    801511775121
                else
                  if j < 363 then
                    797624234783
                  else
                    if j < 364 then
                      793064221885
                    else
                      789780107274
              else
                if j < 368 then
                  if j < 366 then
                    785946798780
                  else
                    if j < 367 then
                      781790451022
                    else
                      778615514729
                else
                  if j < 369 then
                    774499858033
                  else
                    if j < 370 then
                      770222272005
                    else
                      766301244736
            else
              if j < 376 then
                if j < 373 then
                  if j < 372 then
                    762915494789
                  else
                    758659634983
                else
                  if j < 374 then
                    754765050990
                  else
                    if j < 375 then
                      750973881554
                    else
                      746987794286
              else
                if j < 379 then
                  if j < 377 then
                    742658080263
                  else
                    if j < 378 then
                      738923209590
                    else
                      734838860982
                else
                  if j < 380 then
                    731048805021
                  else
                    if j < 381 then
                      726947878702
                    else
                      722888372541
          else
            if j < 393 then
              if j < 387 then
                if j < 384 then
                  if j < 383 then
                    718685055033
                  else
                    715018276458
                else
                  if j < 385 then
                    710811583376
                  else
                    if j < 386 then
                      706415273758
                    else
                      703062108421
              else
                if j < 390 then
                  if j < 388 then
                    698992449009
                  else
                    if j < 389 then
                      694240794791
                    else
                      690587043660
                else
                  if j < 391 then
                    686394129823
                  else
                    if j < 392 then
                      682100001165
                    else
                      678271918201
            else
              if j < 399 then
                if j < 396 then
                  if j < 394 then
                    674517812578
                  else
                    if j < 395 then
                      669903386547
                    else
                      666124636806
                else
                  if j < 397 then
                    661864331988
                  else
                    if j < 398 then
                      657286028018
                    else
                      653825386948
              else
                if j < 402 then
                  if j < 400 then
                    649665936556
                  else
                    if j < 401 then
                      645336914000
                    else
                      641461051899
                else
                  if j < 403 then
                    637543613106
                  else
                    if j < 404 then
                      633165670173
                    else
                      629436628872
        else
          if j < 427 then
            if j < 416 then
              if j < 410 then
                if j < 407 then
                  if j < 406 then
                    625328550223
                  else
                    620818692981
                else
                  if j < 408 then
                    616910557000
                  else
                    if j < 409 then
                      612921845586
                    else
                      609054087368
              else
                if j < 413 then
                  if j < 411 then
                    604720295398
                  else
                    if j < 412 then
                      600968449411
                    else
                      596802847483
                else
                  if j < 414 then
                    592346440069
                  else
                    if j < 415 then
                      588493589164
                    else
                      584432648084
            else
              if j < 421 then
                if j < 418 then
                  if j < 417 then
                    579974086200
                  else
                    576668340574
                else
                  if j < 419 then
                    572666802550
                  else
                    if j < 420 then
                      568518169012
                    else
                      564229145110
              else
                if j < 424 then
                  if j < 422 then
                    560753778936
                  else
                    if j < 423 then
                      556667514275
                    else
                      552469259831
                else
                  if j < 425 then
                    548753981285
                  else
                    if j < 426 then
                      544632070905
                    else
                      540043125794
          else
            if j < 438 then
              if j < 432 then
                if j < 429 then
                  if j < 428 then
                    536599153546
                  else
                    533093336203
                else
                  if j < 430 then
                    528445128980
                  else
                    if j < 431 then
                      524977697231
                    else
                      521235934866
              else
                if j < 435 then
                  if j < 433 then
                    517056032452
                  else
                    if j < 434 then
                      513326725465
                    else
                      509676084921
                else
                  if j < 436 then
                    505942853381
                  else
                    if j < 437 then
                      501775575106
                    else
                      497735912809
            else
              if j < 444 then
                if j < 441 then
                  if j < 439 then
                    494229819380
                  else
                    if j < 440 then
                      490236596595
                    else
                      486568997905
                else
                  if j < 442 then
                    482655552729
                  else
                    if j < 443 then
                      478488951866
                    else
                      475027619998
              else
                if j < 447 then
                  if j < 445 then
                    471406603230
                  else
                    if j < 446 then
                      468025736369
                    else
                      464146690232
                else
                  if j < 448 then
                    460736493814
                  else
                    if j < 449 then
                      456656344860
                    else
                      452551480678
      else
        if j < 495 then
          if j < 472 then
            if j < 461 then
              if j < 455 then
                if j < 452 then
                  if j < 451 then
                    449183155906
                  else
                    446114041749
                else
                  if j < 453 then
                    442158968352
                  else
                    if j < 454 then
                      438558922032
                    else
                      435133619746
              else
                if j < 458 then
                  if j < 456 then
                    431405263462
                  else
                    if j < 457 then
                      427071236940
                    else
                      424179275664
                else
                  if j < 459 then
                    420797102023
                  else
                    if j < 460 then
                      416618207957
                    else
                      413400095788
            else
              if j < 466 then
                if j < 463 then
                  if j < 462 then
                    410207494284
                  else
                    406255315579
                else
                  if j < 464 then
                    403181033477
                  else
                    if j < 465 then
                      399933928949
                    else
                      396469425669
              else
                if j < 469 then
                  if j < 467 then
                    392835008224
                  else
                    if j < 468 then
                      389938155440
                    else
                      386279322088
                else
                  if j < 470 then
                    382945502915
                  else
                    if j < 471 then
                      379292006985
                    else
                      376610275894
          else
            if j < 483 then
              if j < 477 then
                if j < 474 then
                  if j < 473 then
                    373117936014
                  else
                    369605113851
                else
                  if j < 475 then
                    366501058826
                  else
                    if j < 476 then
                      363592201535
                    else
                      359780775072
              else
                if j < 480 then
                  if j < 478 then
                    357041094726
                  else
                    if j < 479 then
                      353635525882
                    else
                      350408065140
                else
                  if j < 481 then
                    346807350026
                  else
                    if j < 482 then
                      344408590261
                    else
                      341133525099
            else
              if j < 489 then
                if j < 486 then
                  if j < 484 then
                    337784925893
                  else
                    if j < 485 then
                      334581232834
                    else
                      332155251014
                else
                  if j < 487 then
                    328543490117
                  else
                    if j < 488 then
                      325676913243
                    else
                      322613108039
              else
                if j < 492 then
                  if j < 490 then
                    319936771950
                  else
                    if j < 491 then
                      316520533335
                    else
                      314054016613
                else
                  if j < 493 then
                    310878348101
                  else
                    if j < 494 then
                      308045173168
                    else
                      304835654058
        else
          if j < 517 then
            if j < 506 then
              if j < 500 then
                if j < 497 then
                  if j < 496 then
                    301989531717
                  else
                    299076484766
                else
                  if j < 498 then
                    296070760261
                  else
                    if j < 499 then
                      293490629000
                    else
                      290919945846
              else
                if j < 503 then
                  if j < 501 then
                    288244148951
                  else
                    if j < 502 then
                      274222910714
                    else
                      261269870508
                else
                  if j < 504 then
                    248246485299
                  else
                    if j < 505 then
                      236359945221
                    else
                      224409209719
            else
              if j < 511 then
                if j < 508 then
                  if j < 507 then
                    213420920954
                  else
                    202795460010
                else
                  if j < 509 then
                    191420139442
                  else
                    if j < 510 then
                      181992480167
                    else
                      172515599993
              else
                if j < 514 then
                  if j < 512 then
                    162878359199
                  else
                    if j < 513 then
                      154409000012
                    else
                      146361111487
                else
                  if j < 515 then
                    137559356652
                  else
                    if j < 516 then
                      130257216584
                    else
                      123291312125
          else
            if j < 528 then
              if j < 522 then
                if j < 519 then
                  if j < 518 then
                    116257656323
                  else
                    109732068390
                else
                  if j < 520 then
                    103628971439
                  else
                    if j < 521 then
                      97216525138
                    else
                      91402676240
              else
                if j < 525 then
                  if j < 523 then
                    85960034679
                  else
                    if j < 524 then
                      80878355625
                    else
                      76179850767
                else
                  if j < 526 then
                    71493156955
                  else
                    if j < 527 then
                      66921535307
                    else
                      62871483577
            else
              if j < 534 then
                if j < 531 then
                  if j < 529 then
                    58829422699
                  else
                    if j < 530 then
                      55280200102
                    else
                      51672146519
                else
                  if j < 532 then
                    48535189169
                  else
                    if j < 533 then
                      45210353075
                    else
                      42082299176
              else
                if j < 537 then
                  if j < 535 then
                    39433762760
                  else
                    if j < 536 then
                      36914115150
                    else
                      34504060305
                else
                  if j < 538 then
                    32221401086
                  else
                    if j < 539 then
                      30014136161
                    else
                      28124807218
    else
      if j < 630 then
        if j < 585 then
          if j < 562 then
            if j < 551 then
              if j < 545 then
                if j < 542 then
                  if j < 541 then
                    26225609520
                  else
                    24370879978
                else
                  if j < 543 then
                    22613487689
                  else
                    if j < 544 then
                      21120799527
                    else
                      19577284328
              else
                if j < 548 then
                  if j < 546 then
                    18285862081
                  else
                    if j < 547 then
                      16996734163
                    else
                      15638943276
                else
                  if j < 549 then
                    14524480526
                  else
                    if j < 550 then
                      13536018531
                    else
                      12566607078
            else
              if j < 556 then
                if j < 553 then
                  if j < 552 then
                    11698132070
                  else
                    10787104040
                else
                  if j < 554 then
                    9992603950
                  else
                    if j < 555 then
                      9234107938
                    else
                      8585694609
              else
                if j < 559 then
                  if j < 557 then
                    7984670068
                  else
                    if j < 558 then
                      7378897279
                    else
                      6848384695
                else
                  if j < 560 then
                    6357680249
                  else
                    if j < 561 then
                      5866444168
                    else
                      5415710025
          else
            if j < 573 then
              if j < 567 then
                if j < 564 then
                  if j < 563 then
                    4933759623
                  else
                    4580163528
                else
                  if j < 565 then
                    4239189196
                  else
                    if j < 566 then
                      3932699368
                    else
                      3635002903
              else
                if j < 570 then
                  if j < 568 then
                    3363740093
                  else
                    if j < 569 then
                      3092127326
                    else
                      2862034709
                else
                  if j < 571 then
                    2644132444
                  else
                    if j < 572 then
                      2428173241
                    else
                      2237516513
            else
              if j < 579 then
                if j < 576 then
                  if j < 574 then
                    2048217472
                  else
                    if j < 575 then
                      1892048472
                    else
                      1752575409
                else
                  if j < 577 then
                    1620935167
                  else
                    if j < 578 then
                      1498179493
                    else
                      1386908557
              else
                if j < 582 then
                  if j < 580 then
                    1281851911
                  else
                    if j < 581 then
                      1185413593
                    else
                      1093219420
                else
                  if j < 583 then
                    1009404364
                  else
                    if j < 584 then
                      937250724
                    else
                      863957132
        else
          if j < 607 then
            if j < 596 then
              if j < 590 then
                if j < 587 then
                  if j < 586 then
                    801827834
                  else
                    741592106
                else
                  if j < 588 then
                    687772948
                  else
                    if j < 589 then
                      633456936
                    else
                      588666611
              else
                if j < 593 then
                  if j < 591 then
                    544857154
                  else
                    if j < 592 then
                      505084363
                    else
                      467520020
                else
                  if j < 594 then
                    435262751
                  else
                    if j < 595 then
                      402666675
                    else
                      376321134
            else
              if j < 601 then
                if j < 598 then
                  if j < 597 then
                    348763941
                  else
                    327158732
                else
                  if j < 599 then
                    302124287
                  else
                    if j < 600 then
                      284206152
                    else
                      266828404
              else
                if j < 604 then
                  if j < 602 then
                    249937704
                  else
                    if j < 603 then
                      236038834
                    else
                      223003870
                else
                  if j < 605 then
                    210499245
                  else
                    if j < 606 then
                      198413399
                    else
                      188389096
          else
            if j < 618 then
              if j < 612 then
                if j < 609 then
                  if j < 608 then
                    179412861
                  else
                    169122425
                else
                  if j < 610 then
                    161606400
                  else
                    if j < 611 then
                      154644780
                    else
                      146876761
              else
                if j < 615 then
                  if j < 613 then
                    141127931
                  else
                    if j < 614 then
                      135832817
                    else
                      131166569
                else
                  if j < 616 then
                    125291130
                  else
                    if j < 617 then
                      121058330
                    else
                      117736203
            else
              if j < 624 then
                if j < 621 then
                  if j < 619 then
                    112729096
                  else
                    if j < 620 then
                      109848839
                    else
                      107313612
                else
                  if j < 622 then
                    105034568
                  else
                    if j < 623 then
                      101040014
                    else
                      100000000
              else
                if j < 627 then
                  if j < 625 then
                    100000000
                  else
                    if j < 626 then
                      100000000
                    else
                      100000000
                else
                  if j < 628 then
                    100000000
                  else
                    if j < 629 then
                      100000000
                    else
                      100000000
      else
        if j < 675 then
          if j < 652 then
            if j < 641 then
              if j < 635 then
                if j < 632 then
                  if j < 631 then
                    100000000
                  else
                    100000000
                else
                  if j < 633 then
                    100000000
                  else
                    if j < 634 then
                      100000000
                    else
                      100000000
              else
                if j < 638 then
                  if j < 636 then
                    100000000
                  else
                    if j < 637 then
                      100000000
                    else
                      100000000
                else
                  if j < 639 then
                    100000000
                  else
                    if j < 640 then
                      100000000
                    else
                      100000000
            else
              if j < 646 then
                if j < 643 then
                  if j < 642 then
                    100000000
                  else
                    100000000
                else
                  if j < 644 then
                    100000000
                  else
                    if j < 645 then
                      100000000
                    else
                      100000000
              else
                if j < 649 then
                  if j < 647 then
                    100000000
                  else
                    if j < 648 then
                      100000000
                    else
                      100000000
                else
                  if j < 650 then
                    100000000
                  else
                    if j < 651 then
                      100000000
                    else
                      100000000
          else
            if j < 663 then
              if j < 657 then
                if j < 654 then
                  if j < 653 then
                    100000000
                  else
                    100000000
                else
                  if j < 655 then
                    100000000
                  else
                    if j < 656 then
                      100000000
                    else
                      100000000
              else
                if j < 660 then
                  if j < 658 then
                    100000000
                  else
                    if j < 659 then
                      100000000
                    else
                      100000000
                else
                  if j < 661 then
                    100000000
                  else
                    if j < 662 then
                      100000000
                    else
                      100000000
            else
              if j < 669 then
                if j < 666 then
                  if j < 664 then
                    100000000
                  else
                    if j < 665 then
                      100000000
                    else
                      100000000
                else
                  if j < 667 then
                    100000000
                  else
                    if j < 668 then
                      100000000
                    else
                      100000000
              else
                if j < 672 then
                  if j < 670 then
                    100000000
                  else
                    if j < 671 then
                      100000000
                    else
                      100000000
                else
                  if j < 673 then
                    100000000
                  else
                    if j < 674 then
                      100000000
                    else
                      100000000
        else
          if j < 698 then
            if j < 686 then
              if j < 680 then
                if j < 677 then
                  if j < 676 then
                    100000000
                  else
                    100000000
                else
                  if j < 678 then
                    100000000
                  else
                    if j < 679 then
                      100000000
                    else
                      100000000
              else
                if j < 683 then
                  if j < 681 then
                    100000000
                  else
                    if j < 682 then
                      100000000
                    else
                      100000000
                else
                  if j < 684 then
                    100000000
                  else
                    if j < 685 then
                      100000000
                    else
                      100000000
            else
              if j < 692 then
                if j < 689 then
                  if j < 687 then
                    100000000
                  else
                    if j < 688 then
                      100000000
                    else
                      100000000
                else
                  if j < 690 then
                    100000000
                  else
                    if j < 691 then
                      100000000
                    else
                      100000000
              else
                if j < 695 then
                  if j < 693 then
                    100000000
                  else
                    if j < 694 then
                      100000000
                    else
                      100000000
                else
                  if j < 696 then
                    100000000
                  else
                    if j < 697 then
                      100000000
                    else
                      100000000
          else
            if j < 709 then
              if j < 703 then
                if j < 700 then
                  if j < 699 then
                    100000000
                  else
                    100000000
                else
                  if j < 701 then
                    100000000
                  else
                    if j < 702 then
                      100000000
                    else
                      100000000
              else
                if j < 706 then
                  if j < 704 then
                    100000000
                  else
                    if j < 705 then
                      100000000
                    else
                      100000000
                else
                  if j < 707 then
                    100000000
                  else
                    if j < 708 then
                      100000000
                    else
                      100000000
            else
              if j < 715 then
                if j < 712 then
                  if j < 710 then
                    100000000
                  else
                    if j < 711 then
                      100000000
                    else
                      100000000
                else
                  if j < 713 then
                    100000000
                  else
                    if j < 714 then
                      100000000
                    else
                      100000000
              else
                if j < 718 then
                  if j < 716 then
                    100000000
                  else
                    if j < 717 then
                      100000000
                    else
                      100000000
                else
                  if j < 719 then
                    100000000
                  else
                    if j < 720 then
                      100000000
                    else
                      100000000

def gridScaled (j : ℕ) : ℕ := if j ≤ 500 then j else 5*j - 2000

def gridFloor (p q : ℕ) : ℕ := if p ≤ 5*q then 100*p/q else 500 + (20*p - 100*q)/q

def boundedValue (e : ℕ → ℕ) (p q : ℕ) : ℕ :=
  if p ≤ 16*q then e (gridFloor p q) else 3*10^13

def interiorValue (e : ℕ → ℕ) (p q : ℕ) : ℕ :=
  if p ≤ 16*q then (if gridFloor p q = 0 then 0 else e (gridFloor p q)) else 0

def recursionSum (e : ℕ → ℕ) (j : ℕ) : ℕ :=
  4*boundedValue e (gridScaled j) 2 +
    ((List.range 98).map fun i => (2*i+5) *
      (if gridScaled j ≤ i+3 then 10^18 else boundedValue e (gridScaled j - (i+3)) (i+3))).sum

def interiorSum (e : ℕ → ℕ) (j : ℕ) : ℕ :=
  4*interiorValue e (gridScaled j) 2 +
    ((List.range 98).map fun i => (2*i+5) *
      (if gridScaled j ≤ i+3 then 0 else interiorValue e (gridScaled j - (i+3)) (i+3))).sum

theorem deficitBound_recursion :
    ∀ j < 720, recursionSum deficitBound (j+1) ≤ 10^4*deficitBound (j+1) := by
  decide +kernel

theorem scaledComparisonVector_recursion :
    ∀ j < 720,
        1000*interiorSum scaledComparisonVector (j+1) ≤ 683*10^4*scaledComparisonVector (j+1) := by
  decide +kernel

theorem deficitBound_bounds :
    deficitBound 0 = 10^18 ∧ ∀ j < 721, 0 < deficitBound j ∧ deficitBound j ≤ 10^18 := by
  decide +kernel

theorem scaledComparisonVector_ge : ∀ j < 720, 10^8 ≤ scaledComparisonVector (j+1) := by
  decide +kernel

end B0141
