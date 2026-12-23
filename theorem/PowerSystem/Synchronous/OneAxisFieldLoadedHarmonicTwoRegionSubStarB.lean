import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoRegionSubStar

/-! # The loaded one-axis machine: `P*` on the region `σ ≥ 11/10 ν`, `D₀ > 0` (assembly)

Continuation of `OneAxisFieldLoadedHarmonicTwoRegionSubStar`: the expansions of
`s ^ b Σ_e T ^ e pStarC b T e` at `s = 11/10 ν + p` for `b ≥ 6`, and their assembly by
`(1 + w) ^ 12 u ^ b = (−s w) ^ b (1 + w) ^ (12 − b)` (`HarmTwoSign.pow_subst`):
`(1 + w)¹² P* = Σ_b (−w) ^ b (1 + w) ^ (12 − b) Σ_e T ^ e pStarA b T e`
(`HarmTwoSign.pStar_subst_coeff`).

Scope.
* Polynomial identities under `u (1 + w) = −s w`, `s = 11/10 ν + p`; no machine hypotheses.

Source: `HarmTwoSign.pStar` (`OneAxisFieldLoadedHarmonicTwoSign`); `HarmTwoSign.pow_subst`,
`HarmTwoSign.sPow2` … (`OneAxisFieldLoadedHarmonicTwoRegionSub`); `HarmTwoSign.pStarA0_eq` …
(`OneAxisFieldLoadedHarmonicTwoRegionSubStar`).

Results.
* `HarmTwoSign.pStarA6_eq` … `HarmTwoSign.pStarA12_eq` — as in `…RegionSubStar`, for `b ≥ 6`.
* `HarmTwoSign.pStar_subst_coeff` — `(1 + w)¹² P*` in the coefficients `pStarA b T e`.

Corrections.
None: an extension (a change of variables for the region certificate of `harmG harmData 2`).

Family and connection conclusions.
None: polynomial identities; no family membership is stated.
-/

noncomputable section

namespace powerlib.Synchronous.OneAxisFieldPumped

namespace HarmTwoSign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 6 pStarC6T1` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA6T1_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (6:ℕ) * pStarC6T1 (11 / 10 * ν + p) ν = pStarA6T1 p ν := by
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  unfold pStarC6T1 pStarA6T1
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination ((-760721690245201920 * ν ^ (26:ℕ))) * h8 + ((-1247848380185444352 * ν ^
      (24:ℕ))) * h10 + ((-947970898346115072 * ν ^ (22:ℕ))) * h12 + ((-431054187116728320 * ν ^
      (20:ℕ))) * h14 + ((-128651763913519104 * ν ^ (18:ℕ))) * h16 + ((-26289540470467584 * ν ^
      (16:ℕ))) * h18 + ((-3742762659250176 * ν ^ (14:ℕ))) * h20 + ((-370914532147728 * ν ^ (12:ℕ)))
      * h22 + ((-25077749586000 * ν ^ (10:ℕ))) * h24 + ((-1102103033186 * ν ^ (8:ℕ))) * h26 +
      ((-28344336506 * ν ^ (6:ℕ))) * h28 + ((-323232552 * ν ^ (4:ℕ))) * h30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 6 pStarC6T2` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA6T2_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (6:ℕ) * pStarC6T2 (11 / 10 * ν + p) ν = pStarA6T2 p ν := by
  have h6 := sPow6 p ν
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  unfold pStarC6T2 pStarA6T2
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (67020543849450700800 * ν ^ (28:ℕ)) * h6 + (161781751023560294400 * ν ^ (26:ℕ))
      * h8 + (165314847773467607040 * ν ^ (24:ℕ)) * h10 + (96369050027223908352 * ν ^ (22:ℕ)) * h12
      + (36228121081288538112 * ν ^ (20:ℕ)) * h14 + (9432021075772649472 * ν ^ (18:ℕ)) * h16 +
      (1790371087936275456 * ν ^ (16:ℕ)) * h18 + (255253506433867008 * ν ^ (14:ℕ)) * h20 +
      (27378134979063448 * ν ^ (12:ℕ)) * h22 + (2153327031492808 * ν ^ (10:ℕ)) * h24 +
      (118335428630563 * ν ^ (8:ℕ)) * h26 + (4216033050449 * ν ^ (6:ℕ)) * h28 + (85478192632 * ν ^
      (4:ℕ)) * h30 + (724135710 * ν ^ (2:ℕ)) * h32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 6 pStarC6T3` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA6T3_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (6:ℕ) * pStarC6T3 (11 / 10 * ν + p) ν = pStarA6T3 p ν := by
  have h6 := sPow6 p ν
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  unfold pStarC6T3 pStarA6T3
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (574990045163563253760 * ν ^ (28:ℕ)) * h6 + (1753239492365578665984 * ν ^
      (26:ℕ)) * h8 + (1987780134597343838208 * ν ^ (24:ℕ)) * h10 + (1224712984559610396672 * ν ^
      (22:ℕ)) * h12 + (478090965177015625728 * ν ^ (20:ℕ)) * h14 + (129252053984158126080 * ν ^
      (18:ℕ)) * h16 + (25519112044243239168 * ν ^ (16:ℕ)) * h18 + (3732092397286748928 * ν ^ (14:ℕ))
      * h20 + (397684256059251048 * ν ^ (12:ℕ)) * h22 + (29860352733119272 * ν ^ (10:ℕ)) * h24 +
      (1508410773554910 * ν ^ (8:ℕ)) * h26 + (47801733205108 * ν ^ (6:ℕ)) * h28 + (835758252094 * ν
      ^ (4:ℕ)) * h30 + (5874973040 * ν ^ (2:ℕ)) * h32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 6 pStarC6T4` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA6T4_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (6:ℕ) * pStarC6T4 (11 / 10 * ν + p) ν = pStarA6T4 p ν := by
  have h6 := sPow6 p ν
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC6T4 pStarA6T4
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (1905691288764426485760 * ν ^ (28:ℕ)) * h6 + (7886656364249333366784 * ν ^
      (26:ℕ)) * h8 + (9709501851691672928256 * ν ^ (24:ℕ)) * h10 + (6126359435005359734784 * ν ^
      (22:ℕ)) * h12 + (2407210949910946830336 * ν ^ (20:ℕ)) * h14 + (657313832127196445184 * ν ^
      (18:ℕ)) * h16 + (131853205772335434240 * ν ^ (16:ℕ)) * h18 + (19422098834301244672 * ν ^
      (14:ℕ)) * h20 + (2035285441439172248 * ν ^ (12:ℕ)) * h22 + (145713317276000154 * ν ^ (10:ℕ)) *
      h24 + (6801437503453459 * ν ^ (8:ℕ)) * h26 + (194614973568099 * ν ^ (6:ℕ)) * h28 +
      (3168383585710 * ν ^ (4:ℕ)) * h30 + (29865289396 * ν ^ (2:ℕ)) * h32 + (216044668) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 6 pStarC6T5` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA6T5_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (6:ℕ) * pStarC6T5 (11 / 10 * ν + p) ν = pStarA6T5 p ν := by
  have h6 := sPow6 p ν
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC6T5 pStarA6T5
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (3331575827734619750400 * ν ^ (28:ℕ)) * h6 + (19378241301631016632320 * ν ^
      (26:ℕ)) * h8 + (24910276071285866889216 * ν ^ (24:ℕ)) * h10 + (15507472548450834579456 * ν ^
      (22:ℕ)) * h12 + (5952604174057507110912 * ν ^ (20:ℕ)) * h14 + (1610551626829405304832 * ν ^
      (18:ℕ)) * h16 + (324056437544094948864 * ν ^ (16:ℕ)) * h18 + (47404165586601824256 * ν ^
      (14:ℕ)) * h20 + (4811362892385563328 * ν ^ (12:ℕ)) * h22 + (326100291696285288 * ν ^ (10:ℕ)) *
      h24 + (14465321247464394 * ν ^ (8:ℕ)) * h26 + (434968025107062 * ν ^ (6:ℕ)) * h28 +
      (10508137343244 * ν ^ (4:ℕ)) * h30 + (223936227912 * ν ^ (2:ℕ)) * h32 + (2592536016) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 6 pStarC6T6` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA6T6_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (6:ℕ) * pStarC6T6 (11 / 10 * ν + p) ν = pStarA6T6 p ν := by
  have h6 := sPow6 p ν
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC6T6 pStarA6T6
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (3556537601500548956160 * ν ^ (28:ℕ)) * h6 + (26459381988513760149504 * ν ^
      (26:ℕ)) * h8 + (33558668523252418609152 * ν ^ (24:ℕ)) * h10 + (19594613129548471861248 * ν ^
      (22:ℕ)) * h12 + (7132497081483063306240 * ν ^ (20:ℕ)) * h14 + (1926817630982253812736 * ν ^
      (18:ℕ)) * h16 + (397833971202412093440 * ν ^ (16:ℕ)) * h18 + (58269046067726738688 * ν ^
      (14:ℕ)) * h20 + (5743741367812713480 * ν ^ (12:ℕ)) * h22 + (389975777214233940 * ν ^ (10:ℕ)) *
      h24 + (20930946306530481 * ν ^ (8:ℕ)) * h26 + (1047210759378423 * ν ^ (6:ℕ)) * h28 +
      (43645881001212 * ν ^ (4:ℕ)) * h30 + (1109118256974 * ν ^ (2:ℕ)) * h32 + (11666412072) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 6 pStarC6T7` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA6T7_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (6:ℕ) * pStarC6T7 (11 / 10 * ν + p) ν = pStarA6T7 p ν := by
  have h6 := sPow6 p ν
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC6T7 pStarA6T7
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (2046322087982624931840 * ν ^ (28:ℕ)) * h6 + (17000425495585930346496 * ν ^
      (26:ℕ)) * h8 + (19746621023374621016064 * ν ^ (24:ℕ)) * h10 + (9854944201853082501120 * ν ^
      (22:ℕ)) * h12 + (3451898347506064926720 * ν ^ (20:ℕ)) * h14 + (1128684717208223373312 * ν ^
      (18:ℕ)) * h16 + (287141995588766913792 * ν ^ (16:ℕ)) * h18 + (47073951416721855744 * ν ^
      (14:ℕ)) * h20 + (5115945657443069736 * ν ^ (12:ℕ)) * h22 + (446321111765641200 * ν ^ (10:ℕ)) *
      h24 + (36829143813516282 * ν ^ (8:ℕ)) * h26 + (2489470423232976 * ν ^ (6:ℕ)) * h28 +
      (108135573468606 * ν ^ (4:ℕ)) * h30 + (2510308426968 * ν ^ (2:ℕ)) * h32 + (23332824144) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 6 pStarC6T8` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA6T8_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (6:ℕ) * pStarC6T8 (11 / 10 * ν + p) ν = pStarA6T8 p ν := by
  have h6 := sPow6 p ν
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC6T8 pStarA6T8
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (586285317855431884800 * ν ^ (28:ℕ)) * h6 + (3694790042069300674560 * ν ^
      (26:ℕ)) * h8 + (3106654571376094740480 * ν ^ (24:ℕ)) * h10 + (958964435817539420160 * ν ^
      (22:ℕ)) * h12 + (722535828467791693824 * ν ^ (20:ℕ)) * h14 + (538113341108713867776 * ν ^
      (18:ℕ)) * h16 + (188802870712635050496 * ν ^ (16:ℕ)) * h18 + (36156129315084161280 * ν ^
      (14:ℕ)) * h20 + (4570265740705715592 * ν ^ (12:ℕ)) * h22 + (462555786657652506 * ν ^ (10:ℕ)) *
      h24 + (39623141752167897 * ν ^ (8:ℕ)) * h26 + (2504182265293077 * ν ^ (6:ℕ)) * h28 +
      (98743172458878 * ν ^ (4:ℕ)) * h30 + (2075774196816 * ν ^ (2:ℕ)) * h32 + (17499618108) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`s ^ 6` times the coefficient of `u ^ 6` in `pStar`, at `s = 11/10 ν + p`**, expanded in
`p, ν` (`pStarA6T e`). -/
@[tmio M, powerlib_domain] theorem pStarA6_eq (p ν T : ℝ) :
    (11 / 10 * ν + p) ^ (6:ℕ) * (T * pStarC6T1 (11 / 10 * ν + p) ν + T ^ (2:ℕ) * pStarC6T2 (11 / 10
        * ν + p) ν + T ^ (3:ℕ) * pStarC6T3 (11 / 10 * ν + p) ν + T ^ (4:ℕ) * pStarC6T4 (11 / 10 * ν
        + p) ν + T ^ (5:ℕ) * pStarC6T5 (11 / 10 * ν + p) ν + T ^ (6:ℕ) * pStarC6T6 (11 / 10 * ν + p)
        ν + T ^ (7:ℕ) * pStarC6T7 (11 / 10 * ν + p) ν + T ^ (8:ℕ) * pStarC6T8 (11 / 10 * ν + p) ν) =
        T * pStarA6T1 p ν + T ^ (2:ℕ) * pStarA6T2 p ν + T ^ (3:ℕ) * pStarA6T3 p ν + T ^ (4:ℕ) *
        pStarA6T4 p ν + T ^ (5:ℕ) * pStarA6T5 p ν + T ^ (6:ℕ) * pStarA6T6 p ν + T ^ (7:ℕ) *
        pStarA6T7 p ν + T ^ (8:ℕ) * pStarA6T8 p ν := by
  have h1 := pStarA6T1_eq p ν
  have h2 := pStarA6T2_eq p ν
  have h3 := pStarA6T3_eq p ν
  have h4 := pStarA6T4_eq p ν
  have h5 := pStarA6T5_eq p ν
  have h6 := pStarA6T6_eq p ν
  have h7 := pStarA6T7_eq p ν
  have h8 := pStarA6T8_eq p ν
  linear_combination T * h1 + T ^ (2:ℕ) * h2 + T ^ (3:ℕ) * h3 + T ^ (4:ℕ) * h4 + T ^ (5:ℕ) * h5 + T
      ^ (6:ℕ) * h6 + T ^ (7:ℕ) * h7 + T ^ (8:ℕ) * h8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 7 pStarC7T2` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA7T2_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (7:ℕ) * pStarC7T2 (11 / 10 * ν + p) ν = pStarA7T2 p ν := by
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  unfold pStarC7T2 pStarA7T2
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (19682470061534085120 * ν ^ (26:ℕ)) * h8 + (32106159968083771392 * ν ^ (24:ℕ))
      * h10 + (24254728334510653440 * ν ^ (22:ℕ)) * h12 + (11087626990872453120 * ν ^ (20:ℕ)) * h14
      + (3399825807689601024 * ν ^ (18:ℕ)) * h16 + (734796778769865216 * ν ^ (16:ℕ)) * h18 +
      (114187647762823680 * ν ^ (14:ℕ)) * h20 + (12749170884895776 * ν ^ (12:ℕ)) * h22 +
      (1005067439137200 * ν ^ (10:ℕ)) * h24 + (53997738033726 * ν ^ (8:ℕ)) * h26 + (1854942550354 *
      ν ^ (6:ℕ)) * h28 + (35991725668 * ν ^ (4:ℕ)) * h30 + (289654284 * ν ^ (2:ℕ)) * h32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 7 pStarC7T3` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA7T3_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (7:ℕ) * pStarC7T3 (11 / 10 * ν + p) ν = pStarA7T3 p ν := by
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  unfold pStarC7T3 pStarA7T3
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (302330700439643750400 * ν ^ (26:ℕ)) * h8 + (540610729844246839296 * ν ^
      (24:ℕ)) * h10 + (427515310002271813632 * ν ^ (22:ℕ)) * h12 + (197577316873009520640 * ν ^
      (20:ℕ)) * h14 + (59736026438510211072 * ν ^ (18:ℕ)) * h16 + (12476261249613923328 * ν ^
      (16:ℕ)) * h18 + (1828017648470896128 * ν ^ (14:ℕ)) * h20 + (186191735584984928 * ν ^ (12:ℕ)) *
      h22 + (12840547144870480 * ν ^ (10:ℕ)) * h24 + (571821380394288 * ν ^ (8:ℕ)) * h26 +
      (15061548140992 * ν ^ (6:ℕ)) * h28 + (194381055816 * ν ^ (4:ℕ)) * h30 + (684249000 * ν ^
      (2:ℕ)) * h32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 7 pStarC7T4` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA7T4_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (7:ℕ) * pStarC7T4 (11 / 10 * ν + p) ν = pStarA7T4 p ν := by
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC7T4 pStarA7T4
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (1854038179003571896320 * ν ^ (26:ℕ)) * h8 + (3577451906811615510528 * ν ^
      (24:ℕ)) * h10 + (2905651750404370268160 * ν ^ (22:ℕ)) * h12 + (1346091061299585343488 * ν ^
      (20:ℕ)) * h14 + (403574863173820987392 * ν ^ (18:ℕ)) * h16 + (83008934215877822976 * ν ^
      (16:ℕ)) * h18 + (11848669218033358080 * ν ^ (14:ℕ)) * h20 + (1158818490544807264 * ν ^ (12:ℕ))
      * h22 + (75842134448967048 * ν ^ (10:ℕ)) * h24 + (3234963457880210 * ν ^ (8:ℕ)) * h26 +
      (90110359353006 * ν ^ (6:ℕ)) * h28 + (1885189467344 * ν ^ (4:ℕ)) * h30 + (36611168848 * ν ^
      (2:ℕ)) * h32 + (432089336) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 7 pStarC7T5` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA7T5_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (7:ℕ) * pStarC7T5 (11 / 10 * ν + p) ν = pStarA7T5 p ν := by
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC7T5 pStarA7T5
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (5617271674247734886400 * ν ^ (26:ℕ)) * h8 + (11750147847052005998592 * ν ^
      (24:ℕ)) * h10 + (9742505868624855564288 * ν ^ (22:ℕ)) * h12 + (4540620663446989455360 * ν ^
      (20:ℕ)) * h14 + (1378530732943956713472 * ν ^ (18:ℕ)) * h16 + (290265822352061061120 * ν ^
      (16:ℕ)) * h18 + (42837327066381014016 * ν ^ (14:ℕ)) * h20 + (4432033352401800000 * ν ^ (12:ℕ))
      * h22 + (326540881830795552 * ν ^ (10:ℕ)) * h24 + (17875917558739152 * ν ^ (8:ℕ)) * h26 +
      (765005650171344 * ν ^ (6:ℕ)) * h28 + (25109349529536 * ν ^ (4:ℕ)) * h30 + (537287339136 * ν ^
      (2:ℕ)) * h32 + (5185072032) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 7 pStarC7T6` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA7T6_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (7:ℕ) * pStarC7T6 (11 / 10 * ν + p) ν = pStarA7T6 p ν := by
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC7T6 pStarA7T6
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (8429797784319185387520 * ν ^ (26:ℕ)) * h8 + (19904767875006496505856 * ν ^
      (24:ℕ)) * h10 + (16997466097030178930688 * ν ^ (22:ℕ)) * h12 + (8159461052956696682496 * ν ^
      (20:ℕ)) * h14 + (2639807418281611345920 * ν ^ (18:ℕ)) * h16 + (610435877543586639360 * ν ^
      (16:ℕ)) * h18 + (101058507003007005696 * ν ^ (14:ℕ)) * h20 + (12132663801104981088 * ν ^
      (12:ℕ)) * h22 + (1091110617497731968 * ν ^ (10:ℕ)) * h24 + (75040270833101058 * ν ^ (8:ℕ)) *
      h26 + (3833051648989518 * ν ^ (6:ℕ)) * h28 + (132945645995316 * ν ^ (4:ℕ)) * h30 +
      (2691400209372 * ν ^ (2:ℕ)) * h32 + (23332824144) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 7 pStarC7T7` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA7T7_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (7:ℕ) * pStarC7T7 (11 / 10 * ν + p) ν = pStarA7T7 p ν := by
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC7T7 pStarA7T7
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (5401682505273012387840 * ν ^ (26:ℕ)) * h8 + (16402856961835460984832 * ν ^
      (24:ℕ)) * h10 + (14967220533778410504192 * ν ^ (22:ℕ)) * h12 + (7884789844149862686720 * ν ^
      (20:ℕ)) * h14 + (2968455262990306258944 * ν ^ (18:ℕ)) * h16 + (808850854423500604416 * ν ^
      (16:ℕ)) * h18 + (155537929580841321984 * ν ^ (14:ℕ)) * h20 + (21464117508879616608 * ν ^
      (12:ℕ)) * h22 + (2185977148632846288 * ν ^ (10:ℕ)) * h24 + (164108947357197792 * ν ^ (8:ℕ)) *
      h26 + (8679655390749840 * ν ^ (6:ℕ)) * h28 + (297073509566040 * ν ^ (4:ℕ)) * h30 +
      (5740844436216 * ν ^ (2:ℕ)) * h32 + (46665648288) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 7 pStarC7T8` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA7T8_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (7:ℕ) * pStarC7T8 (11 / 10 * ν + p) ν = pStarA7T8 p ν := by
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC7T8 pStarA7T8
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (943949694320970301440 * ν ^ (26:ℕ)) * h8 + (5509064164530132615168 * ν ^
      (24:ℕ)) * h10 + (5818856772874514006016 * ν ^ (22:ℕ)) * h12 + (3711009927436915580928 * ν ^
      (20:ℕ)) * h14 + (1715246307596010092544 * ν ^ (18:ℕ)) * h16 + (542147829330718674432 * ν ^
      (16:ℕ)) * h18 + (114918343206375585024 * ν ^ (14:ℕ)) * h20 + (16949427269475548448 * ν ^
      (12:ℕ)) * h22 + (1798885600556608008 * ν ^ (10:ℕ)) * h24 + (137170382980569678 * ν ^ (8:ℕ)) *
      h26 + (7205417857429650 * ν ^ (6:ℕ)) * h28 + (240958433734200 * ν ^ (4:ℕ)) * h30 +
      (4496299438248 * ν ^ (2:ℕ)) * h32 + (34999236216) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`s ^ 7` times the coefficient of `u ^ 7` in `pStar`, at `s = 11/10 ν + p`**, expanded in
`p, ν` (`pStarA7T e`). -/
@[tmio M, powerlib_domain] theorem pStarA7_eq (p ν T : ℝ) :
    (11 / 10 * ν + p) ^ (7:ℕ) * (T ^ (2:ℕ) * pStarC7T2 (11 / 10 * ν + p) ν + T ^ (3:ℕ) * pStarC7T3
        (11 / 10 * ν + p) ν + T ^ (4:ℕ) * pStarC7T4 (11 / 10 * ν + p) ν + T ^ (5:ℕ) * pStarC7T5 (11
        / 10 * ν + p) ν + T ^ (6:ℕ) * pStarC7T6 (11 / 10 * ν + p) ν + T ^ (7:ℕ) * pStarC7T7 (11 / 10
        * ν + p) ν + T ^ (8:ℕ) * pStarC7T8 (11 / 10 * ν + p) ν) = T ^ (2:ℕ) * pStarA7T2 p ν + T ^
        (3:ℕ) * pStarA7T3 p ν + T ^ (4:ℕ) * pStarA7T4 p ν + T ^ (5:ℕ) * pStarA7T5 p ν + T ^ (6:ℕ) *
        pStarA7T6 p ν + T ^ (7:ℕ) * pStarA7T7 p ν + T ^ (8:ℕ) * pStarA7T8 p ν := by
  have h2 := pStarA7T2_eq p ν
  have h3 := pStarA7T3_eq p ν
  have h4 := pStarA7T4_eq p ν
  have h5 := pStarA7T5_eq p ν
  have h6 := pStarA7T6_eq p ν
  have h7 := pStarA7T7_eq p ν
  have h8 := pStarA7T8_eq p ν
  linear_combination T ^ (2:ℕ) * h2 + T ^ (3:ℕ) * h3 + T ^ (4:ℕ) * h4 + T ^ (5:ℕ) * h5 + T ^ (6:ℕ) *
      h6 + T ^ (7:ℕ) * h7 + T ^ (8:ℕ) * h8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 8 pStarC8T2` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA8T2_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (8:ℕ) * pStarC8T2 (11 / 10 * ν + p) ν = pStarA8T2 p ν := by
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  unfold pStarC8T2 pStarA8T2
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (2311053236187955200 * ν ^ (26:ℕ)) * h8 + (3976134994899763200 * ν ^ (24:ℕ)) *
      h10 + (3184444901516378112 * ν ^ (22:ℕ)) * h12 + (1550532799628034048 * ν ^ (20:ℕ)) * h14 +
      (506508057464730624 * ν ^ (18:ℕ)) * h16 + (115483844751540480 * ν ^ (16:ℕ)) * h18 +
      (18633953473868160 * ν ^ (14:ℕ)) * h20 + (2125843653981024 * ν ^ (12:ℕ)) * h22 +
      (169089585297732 * ν ^ (10:ℕ)) * h24 + (9090458944541 * ν ^ (8:ℕ)) * h26 + (311155378575 * ν ^
      (6:ℕ)) * h28 + (6010383840 * ν ^ (4:ℕ)) * h30 + (48275714 * ν ^ (2:ℕ)) * h32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 8 pStarC8T3` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA8T3_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (8:ℕ) * pStarC8T3 (11 / 10 * ν + p) ν = pStarA8T3 p ν := by
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  unfold pStarC8T3 pStarA8T3
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (42523379545858375680 * ν ^ (26:ℕ)) * h8 + (109100088831095341056 * ν ^ (24:ℕ))
      * h10 + (104336767116546932736 * ν ^ (22:ℕ)) * h12 + (53495207517822418944 * ν ^ (20:ℕ)) * h14
      + (16784797308803057664 * ν ^ (18:ℕ)) * h16 + (3416264048060425728 * ν ^ (16:ℕ)) * h18 +
      (456673289696066304 * ν ^ (14:ℕ)) * h20 + (39029706690516288 * ν ^ (12:ℕ)) * h22 +
      (1936693917097576 * ν ^ (10:ℕ)) * h24 + (36287197125566 * ν ^ (8:ℕ)) * h26 + ((-1232695644538
      * ν ^ (6:ℕ))) * h28 + ((-75269762480 * ν ^ (4:ℕ))) * h30 + ((-1068363024 * ν ^ (2:ℕ))) * h32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 8 pStarC8T4` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA8T4_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (8:ℕ) * pStarC8T4 (11 / 10 * ν + p) ν = pStarA8T4 p ν := by
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC8T4 pStarA8T4
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (282600083435689082880 * ν ^ (26:ℕ)) * h8 + (951241725958063915008 * ν ^
      (24:ℕ)) * h10 + (988779937031144865792 * ν ^ (22:ℕ)) * h12 + (527567702905476292608 * ν ^
      (20:ℕ)) * h14 + (171686406182725186560 * ν ^ (18:ℕ)) * h16 + (36851531095002523392 * ν ^
      (16:ℕ)) * h18 + (5378806952610470784 * ν ^ (14:ℕ)) * h20 + (541371258355597824 * ν ^ (12:ℕ)) *
      h22 + (38241955316005092 * ν ^ (10:ℕ)) * h24 + (1971488489909655 * ν ^ (8:ℕ)) * h26 +
      (78997545619203 * ν ^ (6:ℕ)) * h28 + (2502602551218 * ν ^ (4:ℕ)) * h30 + (54113202064 * ν ^
      (2:ℕ)) * h32 + (540111670) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 8 pStarC8T5` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA8T5_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (8:ℕ) * pStarC8T5 (11 / 10 * ν + p) ν = pStarA8T5 p ν := by
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC8T5 pStarA8T5
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (874926237666823372800 * ν ^ (26:ℕ)) * h8 + (3938653603286640230400 * ν ^
      (24:ℕ)) * h10 + (4410789154613108932608 * ν ^ (22:ℕ)) * h12 + (2482715121403899248640 * ν ^
      (20:ℕ)) * h14 + (870894289798677024768 * ν ^ (18:ℕ)) * h16 + (208727929997125714944 * ν ^
      (16:ℕ)) * h18 + (35395193106904352256 * ν ^ (14:ℕ)) * h20 + (4337012842342318080 * ν ^ (12:ℕ))
      * h22 + (390667608836722320 * ν ^ (10:ℕ)) * h24 + (25982815689358692 * ν ^ (8:ℕ)) * h26 +
      (1246064003973996 * ν ^ (6:ℕ)) * h28 + (40341219668664 * ν ^ (4:ℕ)) * h30 + (773366646792 * ν
      ^ (2:ℕ)) * h32 + (6481340040) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 8 pStarC8T6` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA8T6_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (8:ℕ) * pStarC8T6 (11 / 10 * ν + p) ν = pStarA8T6 p ν := by
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC8T6 pStarA8T6
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (1287314428887595745280 * ν ^ (26:ℕ)) * h8 + (8714071234799927820288 * ν ^
      (24:ℕ)) * h10 + (10614427502975080464384 * ν ^ (22:ℕ)) * h12 + (6421921286969315524608 * ν ^
      (20:ℕ)) * h14 + (2485682081387924585472 * ν ^ (18:ℕ)) * h16 + (671104771331706793728 * ν ^
      (16:ℕ)) * h18 + (128822901394473180288 * ν ^ (14:ℕ)) * h20 + (17759380055597724384 * ν ^
      (12:ℕ)) * h22 + (1768699667588802732 * ν ^ (10:ℕ)) * h24 + (126148080987521883 * ν ^ (8:ℕ)) *
      h26 + (6238042960781277 * ν ^ (6:ℕ)) * h28 + (200306952903564 * ν ^ (4:ℕ)) * h30 +
      (3691073900682 * ν ^ (2:ℕ)) * h32 + (29166030180) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 8 pStarC8T7` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA8T7_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (8:ℕ) * pStarC8T7 (11 / 10 * ν + p) ν = pStarA8T7 p ν := by
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC8T7 pStarA8T7
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (769234069665160888320 * ν ^ (26:ℕ)) * h8 + (10286555369501425139712 * ν ^
      (24:ℕ)) * h10 + (13770021026869558640640 * ν ^ (22:ℕ)) * h12 + (9070649134841647005696 * ν ^
      (20:ℕ)) * h14 + (3882724369215926888448 * ν ^ (18:ℕ)) * h16 + (1155728382511392585216 * ν ^
      (16:ℕ)) * h18 + (240393967200345339648 * ν ^ (14:ℕ)) * h20 + (35217478330593559488 * ν ^
      (12:ℕ)) * h22 + (3656475320009438664 * ν ^ (10:ℕ)) * h24 + (266830793527975902 * ν ^ (8:ℕ)) *
      h26 + (13269170862263934 * ν ^ (6:ℕ)) * h28 + (422157255342120 * ν ^ (4:ℕ)) * h30 +
      (7612842779352 * ν ^ (2:ℕ)) * h32 + (58332060360) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 8 pStarC8T8` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA8T8_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (8:ℕ) * pStarC8T8 (11 / 10 * ν + p) ν = pStarA8T8 p ν := by
  have h8 := sPow8 p ν
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC8T8 pStarA8T8
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (102697428183102259200 * ν ^ (26:ℕ)) * h8 + (5338811656115274645504 * ν ^
      (24:ℕ)) * h10 + (7812721904979623804928 * ν ^ (22:ℕ)) * h12 + (5583977180264812290048 * ν ^
      (20:ℕ)) * h14 + (2594042671067353340928 * ν ^ (18:ℕ)) * h16 + (823886737630816962816 * ν ^
      (16:ℕ)) * h18 + (179150097089440996992 * ν ^ (14:ℕ)) * h20 + (27000768009883614912 * ν ^
      (12:ℕ)) * h22 + (2848906323896845932 * ν ^ (10:ℕ)) * h24 + (209195951957175537 * ν ^ (8:ℕ)) *
      h26 + (10383675539298849 * ν ^ (6:ℕ)) * h28 + (327539192197554 * ν ^ (4:ℕ)) * h30 +
      (5821788117780 * ν ^ (2:ℕ)) * h32 + (43749045270) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`s ^ 8` times the coefficient of `u ^ 8` in `pStar`, at `s = 11/10 ν + p`**, expanded in
`p, ν` (`pStarA8T e`). -/
@[tmio M, powerlib_domain] theorem pStarA8_eq (p ν T : ℝ) :
    (11 / 10 * ν + p) ^ (8:ℕ) * (T ^ (2:ℕ) * pStarC8T2 (11 / 10 * ν + p) ν + T ^ (3:ℕ) * pStarC8T3
        (11 / 10 * ν + p) ν + T ^ (4:ℕ) * pStarC8T4 (11 / 10 * ν + p) ν + T ^ (5:ℕ) * pStarC8T5 (11
        / 10 * ν + p) ν + T ^ (6:ℕ) * pStarC8T6 (11 / 10 * ν + p) ν + T ^ (7:ℕ) * pStarC8T7 (11 / 10
        * ν + p) ν + T ^ (8:ℕ) * pStarC8T8 (11 / 10 * ν + p) ν) = T ^ (2:ℕ) * pStarA8T2 p ν + T ^
        (3:ℕ) * pStarA8T3 p ν + T ^ (4:ℕ) * pStarA8T4 p ν + T ^ (5:ℕ) * pStarA8T5 p ν + T ^ (6:ℕ) *
        pStarA8T6 p ν + T ^ (7:ℕ) * pStarA8T7 p ν + T ^ (8:ℕ) * pStarA8T8 p ν := by
  have h2 := pStarA8T2_eq p ν
  have h3 := pStarA8T3_eq p ν
  have h4 := pStarA8T4_eq p ν
  have h5 := pStarA8T5_eq p ν
  have h6 := pStarA8T6_eq p ν
  have h7 := pStarA8T7_eq p ν
  have h8 := pStarA8T8_eq p ν
  linear_combination T ^ (2:ℕ) * h2 + T ^ (3:ℕ) * h3 + T ^ (4:ℕ) * h4 + T ^ (5:ℕ) * h5 + T ^ (6:ℕ) *
      h6 + T ^ (7:ℕ) * h7 + T ^ (8:ℕ) * h8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 9 pStarC9T3` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA9T3_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (9:ℕ) * pStarC9T3 (11 / 10 * ν + p) ν = pStarA9T3 p ν := by
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  unfold pStarC9T3 pStarA9T3
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (10818617961904865280 * ν ^ (24:ℕ)) * h10 + (14857865573827608576 * ν ^ (22:ℕ))
      * h12 + (8757730861011173376 * ν ^ (20:ℕ)) * h14 + (2845075184307044352 * ν ^ (18:ℕ)) * h16 +
      (544183502543013888 * ν ^ (16:ℕ)) * h18 + (58968554397820416 * ν ^ (14:ℕ)) * h20 +
      (2573968662109440 * ν ^ (12:ℕ)) * h22 + ((-163181356187456 * ν ^ (10:ℕ))) * h24 +
      ((-29625188091192 * ν ^ (8:ℕ))) * h26 + ((-1758509070938 * ν ^ (6:ℕ))) * h28 + ((-49357734426
      * ν ^ (4:ℕ))) * h30 + ((-537563816 * ν ^ (2:ℕ))) * h32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 9 pStarC9T4` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA9T4_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (9:ℕ) * pStarC9T4 (11 / 10 * ν + p) ν = pStarA9T4 p ν := by
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC9T4 pStarA9T4
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (151997757357671055360 * ν ^ (24:ℕ)) * h10 + (227556036716490915840 * ν ^
      (22:ℕ)) * h12 + (148825583266485436416 * ν ^ (20:ℕ)) * h14 + (56968686696528175104 * ν ^
      (18:ℕ)) * h16 + (14337101778318692352 * ν ^ (16:ℕ)) * h18 + (2499122294227348992 * ν ^ (14:ℕ))
      * h20 + (310793363791994112 * ν ^ (12:ℕ)) * h22 + (28068812277415328 * ν ^ (10:ℕ)) * h24 +
      (1846764612524816 * ν ^ (8:ℕ)) * h26 + (86740147590418 * ν ^ (6:ℕ)) * h28 + (2746110116578 * ν
      ^ (4:ℕ)) * h30 + (51836337848 * ν ^ (2:ℕ)) * h32 + (432089336) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 9 pStarC9T5` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA9T5_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (9:ℕ) * pStarC9T5 (11 / 10 * ν + p) ν = pStarA9T5 p ν := by
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC9T5 pStarA9T5
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (873523556744303738880 * ν ^ (24:ℕ)) * h10 + (1429636173242881277952 * ν ^
      (22:ℕ)) * h12 + (1023394921711352414208 * ν ^ (20:ℕ)) * h14 + (438182445381717196800 * ν ^
      (18:ℕ)) * h16 + (125842582415874945024 * ν ^ (16:ℕ)) * h18 + (25155033001317024768 * ν ^
      (14:ℕ)) * h20 + (3551036386387769856 * ν ^ (12:ℕ)) * h22 + (355449152641338240 * ν ^ (10:ℕ)) *
      h24 + (25015187623280880 * ν ^ (8:ℕ)) * h26 + (1204619056074276 * ν ^ (6:ℕ)) * h28 +
      (37482610926852 * ν ^ (4:ℕ)) * h30 + (670983425232 * ν ^ (2:ℕ)) * h32 + (5185072032) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 9 pStarC9T6` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA9T6_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (9:ℕ) * pStarC9T6 (11 / 10 * ν + p) ν = pStarA9T6 p ν := by
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC9T6 pStarA9T6
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (2574859963098810286080 * ν ^ (24:ℕ)) * h10 + (4590323281428876361728 * ν ^
      (22:ℕ)) * h12 + (3538560131484974972928 * ν ^ (20:ℕ)) * h14 + (1635503226585835290624 * ν ^
      (18:ℕ)) * h16 + (505309291400278867968 * ν ^ (16:ℕ)) * h18 + (107364202810987889664 * ν ^
      (14:ℕ)) * h20 + (15871457371491795456 * ν ^ (12:ℕ)) * h22 + (1639267544621003328 * ν ^ (10:ℕ))
      * h24 + (117412598748566016 * ν ^ (8:ℕ)) * h26 + (5682806085632652 * ν ^ (6:ℕ)) * h28 +
      (175726963751436 * ν ^ (4:ℕ)) * h30 + (3094546352976 * ν ^ (2:ℕ)) * h32 + (23332824144) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 9 pStarC9T7` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA9T7_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (9:ℕ) * pStarC9T7 (11 / 10 * ν + p) ν = pStarA9T7 p ν := by
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC9T7 pStarA9T7
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (3898241266553664307200 * ν ^ (24:ℕ)) * h10 + (7500379418996301103104 * ν ^
      (22:ℕ)) * h12 + (6125979896774236569600 * ν ^ (20:ℕ)) * h14 + (2982456047789337378816 * ν ^
      (18:ℕ)) * h16 + (962118696701547841536 * ν ^ (16:ℕ)) * h18 + (211022269075804091904 * ν ^
      (14:ℕ)) * h20 + (31873987777862027520 * ν ^ (12:ℕ)) * h22 + (3335998321626662592 * ν ^ (10:ℕ))
      * h24 + (240514305992425224 * ν ^ (8:ℕ)) * h26 + (11652254113285494 * ν ^ (6:ℕ)) * h28 +
      (358901062516566 * ν ^ (4:ℕ)) * h30 + (6266763469656 * ν ^ (2:ℕ)) * h32 + (46665648288) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 9 pStarC9T8` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA9T8_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (9:ℕ) * pStarC9T8 (11 / 10 * ν + p) ν = pStarA9T8 p ν := by
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC9T8 pStarA9T8
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (2423225982639428075520 * ν ^ (24:ℕ)) * h10 + (4966827762091155259392 * ν ^
      (22:ℕ)) * h12 + (4235817747804844916736 * ν ^ (20:ℕ)) * h14 + (2135654776769688428544 * ν ^
      (18:ℕ)) * h16 + (707253539804895522816 * ν ^ (16:ℕ)) * h18 + (157875325850336030208 * ν ^
      (14:ℕ)) * h20 + (24108041340370780416 * ν ^ (12:ℕ)) * h22 + (2538487320582896928 * ν ^ (10:ℕ))
      * h24 + (183452740748095536 * ν ^ (8:ℕ)) * h26 + (8882952424106274 * ν ^ (6:ℕ)) * h28 +
      (272762159903442 * ν ^ (4:ℕ)) * h30 + (4736554340472 * ν ^ (2:ℕ)) * h32 + (34999236216) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`s ^ 9` times the coefficient of `u ^ 9` in `pStar`, at `s = 11/10 ν + p`**, expanded in
`p, ν` (`pStarA9T e`). -/
@[tmio M, powerlib_domain] theorem pStarA9_eq (p ν T : ℝ) :
    (11 / 10 * ν + p) ^ (9:ℕ) * (T ^ (3:ℕ) * pStarC9T3 (11 / 10 * ν + p) ν + T ^ (4:ℕ) * pStarC9T4
        (11 / 10 * ν + p) ν + T ^ (5:ℕ) * pStarC9T5 (11 / 10 * ν + p) ν + T ^ (6:ℕ) * pStarC9T6 (11
        / 10 * ν + p) ν + T ^ (7:ℕ) * pStarC9T7 (11 / 10 * ν + p) ν + T ^ (8:ℕ) * pStarC9T8 (11 / 10
        * ν + p) ν) = T ^ (3:ℕ) * pStarA9T3 p ν + T ^ (4:ℕ) * pStarA9T4 p ν + T ^ (5:ℕ) * pStarA9T5
        p ν + T ^ (6:ℕ) * pStarA9T6 p ν + T ^ (7:ℕ) * pStarA9T7 p ν + T ^ (8:ℕ) * pStarA9T8 p ν :=
        by
  have h3 := pStarA9T3_eq p ν
  have h4 := pStarA9T4_eq p ν
  have h5 := pStarA9T5_eq p ν
  have h6 := pStarA9T6_eq p ν
  have h7 := pStarA9T7_eq p ν
  have h8 := pStarA9T8_eq p ν
  linear_combination T ^ (3:ℕ) * h3 + T ^ (4:ℕ) * h4 + T ^ (5:ℕ) * h5 + T ^ (6:ℕ) * h6 + T ^ (7:ℕ) *
      h7 + T ^ (8:ℕ) * h8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 10 pStarC10T3` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA10T3_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (10:ℕ) * pStarC10T3 (11 / 10 * ν + p) ν = pStarA10T3 p ν := by
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  unfold pStarC10T3 pStarA10T3
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (924421294475182080 * ν ^ (24:ℕ)) * h10 + (1401169643493654528 * ν ^ (22:ℕ)) *
      h12 + (880095365476909056 * ν ^ (20:ℕ)) * h14 + (299045749110571008 * ν ^ (18:ℕ)) * h16 +
      (57707828384237568 * ν ^ (16:ℕ)) * h18 + (5863631764584960 * ν ^ (14:ℕ)) * h20 +
      (145241531253504 * ν ^ (12:ℕ)) * h22 + ((-35589694618176 * ν ^ (10:ℕ))) * h24 +
      ((-4597148336728 * ν ^ (8:ℕ))) * h26 + ((-253775271278 * ν ^ (6:ℕ))) * h28 + ((-6930303790 * ν
      ^ (4:ℕ))) * h30 + ((-74900232 * ν ^ (2:ℕ))) * h32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 10 pStarC10T4` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA10T4_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (10:ℕ) * pStarC10T4 (11 / 10 * ν + p) ν = pStarA10T4 p ν := by
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC10T4 pStarA10T4
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (16257617557349990400 * ν ^ (24:ℕ)) * h10 + (37037840135098466304 * ν ^ (22:ℕ))
      * h12 + (32523694497190379520 * ν ^ (20:ℕ)) * h14 + (15935131501308297216 * ν ^ (18:ℕ)) * h16
      + (5012339847273916416 * ν ^ (16:ℕ)) * h18 + (1064382641305818624 * ν ^ (14:ℕ)) * h20 +
      (155902272118463232 * ν ^ (12:ℕ)) * h22 + (15876207282604032 * ν ^ (10:ℕ)) * h24 +
      (1118401813948104 * ν ^ (8:ℕ)) * h26 + (53263705850214 * ν ^ (6:ℕ)) * h28 + (1627289396386 * ν
      ^ (4:ℕ)) * h30 + (28526492384 * ν ^ (2:ℕ)) * h32 + (216044668) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 10 pStarC10T5` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA10T5_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (10:ℕ) * pStarC10T5 (11 / 10 * ν + p) ν = pStarA10T5 p ν := by
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC10T5 pStarA10T5
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (111893494185433497600 * ν ^ (24:ℕ)) * h10 + (319387985213996924928 * ν ^
      (22:ℕ)) * h12 + (312328526713558401024 * ν ^ (20:ℕ)) * h14 + (165021604538553335808 * ν ^
      (18:ℕ)) * h16 + (55183082112844148736 * ν ^ (16:ℕ)) * h18 + (12289260529061342208 * ν ^
      (14:ℕ)) * h20 + (1863214133176668672 * ν ^ (12:ℕ)) * h22 + (194150146786646400 * ν ^ (10:ℕ)) *
      h24 + (13856440543961712 * ν ^ (8:ℕ)) * h26 + (662678365333404 * ν ^ (6:ℕ)) * h28 +
      (20162525594652 * ν ^ (4:ℕ)) * h30 + (349135743840 * ν ^ (2:ℕ)) * h32 + (2592536016) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 10 pStarC10T6` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA10T6_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (10:ℕ) * pStarC10T6 (11 / 10 * ν + p) ν = pStarA10T6 p ν := by
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC10T6 pStarA10T6
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (378723849080301158400 * ν ^ (24:ℕ)) * h10 + (1252764303373941866496 * ν ^
      (22:ℕ)) * h12 + (1292302986252510560256 * ν ^ (20:ℕ)) * h14 + (705439692036186144768 * ν ^
      (18:ℕ)) * h16 + (241562500926549995520 * ν ^ (16:ℕ)) * h18 + (54709862707475813376 * ν ^
      (14:ℕ)) * h20 + (8389419717631449600 * ν ^ (12:ℕ)) * h22 + (880426910272292352 * ν ^ (10:ℕ)) *
      h24 + (63073036891541232 * ν ^ (8:ℕ)) * h26 + (3019345848844020 * ν ^ (6:ℕ)) * h28 +
      (91717920923724 * ν ^ (4:ℕ)) * h30 + (1581568043184 * ν ^ (2:ℕ)) * h32 + (11666412072) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 10 pStarC10T7` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA10T7_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (10:ℕ) * pStarC10T7 (11 / 10 * ν + p) ν = pStarA10T7 p ν := by
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC10T7 pStarA10T7
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (632650823406452736000 * ν ^ (24:ℕ)) * h10 + (2325723248441438502912 * ν ^
      (22:ℕ)) * h12 + (2477068078927399354368 * ν ^ (20:ℕ)) * h14 + (1376935503427691642880 * ν ^
      (18:ℕ)) * h16 + (477392821522474715136 * ν ^ (16:ℕ)) * h18 + (109027696356570143232 * ν ^
      (14:ℕ)) * h20 + (16808359278655003392 * ν ^ (12:ℕ)) * h22 + (1769551711235898048 * ν ^ (10:ℕ))
      * h24 + (126963567645051240 * ν ^ (8:ℕ)) * h26 + (6079018445752914 * ν ^ (6:ℕ)) * h28 +
      (184473362331378 * ν ^ (4:ℕ)) * h30 + (3173938946856 * ν ^ (2:ℕ)) * h32 + (23332824144) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 10 pStarC10T8` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA10T8_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (10:ℕ) * pStarC10T8 (11 / 10 * ν + p) ν = pStarA10T8 p ν := by
  have h10 := sPow10 p ν
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC10T8 pStarA10T8
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (418329523915472240640 * ν ^ (24:ℕ)) * h10 + (1666185788162737963008 * ν ^
      (22:ℕ)) * h12 + (1812791501314148007936 * ν ^ (20:ℕ)) * h14 + (1019355069926236372992 * ν ^
      (18:ℕ)) * h16 + (356082647943448700928 * ν ^ (16:ℕ)) * h18 + (81714227560107185664 * ν ^
      (14:ℕ)) * h20 + (12634291623551097600 * ν ^ (12:ℕ)) * h22 + (1332245818813372416 * ν ^ (10:ℕ))
      * h24 + (95649611622627528 * ν ^ (8:ℕ)) * h26 + (4579230996876582 * ν ^ (6:ℕ)) * h28 +
      (138852484807986 * ν ^ (4:ℕ)) * h30 + (2385522896112 * ν ^ (2:ℕ)) * h32 + (17499618108) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`s ^ 10` times the coefficient of `u ^ 10` in `pStar`, at `s = 11/10 ν + p`**, expanded in
`p, ν` (`pStarA10T e`). -/
@[tmio M, powerlib_domain] theorem pStarA10_eq (p ν T : ℝ) :
    (11 / 10 * ν + p) ^ (10:ℕ) * (T ^ (3:ℕ) * pStarC10T3 (11 / 10 * ν + p) ν + T ^ (4:ℕ) *
        pStarC10T4 (11 / 10 * ν + p) ν + T ^ (5:ℕ) * pStarC10T5 (11 / 10 * ν + p) ν + T ^ (6:ℕ) *
        pStarC10T6 (11 / 10 * ν + p) ν + T ^ (7:ℕ) * pStarC10T7 (11 / 10 * ν + p) ν + T ^ (8:ℕ) *
        pStarC10T8 (11 / 10 * ν + p) ν) = T ^ (3:ℕ) * pStarA10T3 p ν + T ^ (4:ℕ) * pStarA10T4 p ν +
        T ^ (5:ℕ) * pStarA10T5 p ν + T ^ (6:ℕ) * pStarA10T6 p ν + T ^ (7:ℕ) * pStarA10T7 p ν + T ^
        (8:ℕ) * pStarA10T8 p ν := by
  have h3 := pStarA10T3_eq p ν
  have h4 := pStarA10T4_eq p ν
  have h5 := pStarA10T5_eq p ν
  have h6 := pStarA10T6_eq p ν
  have h7 := pStarA10T7_eq p ν
  have h8 := pStarA10T8_eq p ν
  linear_combination T ^ (3:ℕ) * h3 + T ^ (4:ℕ) * h4 + T ^ (5:ℕ) * h5 + T ^ (6:ℕ) * h6 + T ^ (7:ℕ) *
      h7 + T ^ (8:ℕ) * h8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 11 pStarC11T4` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA11T4_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (11:ℕ) * pStarC11T4 (11 / 10 * ν + p) ν = pStarA11T4 p ν := by
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC11T4 pStarA11T4
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (3688055789416611840 * ν ^ (22:ℕ)) * h12 + (5322564425443442688 * ν ^ (20:ℕ)) *
      h14 + (3340528219755970560 * ν ^ (18:ℕ)) * h16 + (1228477400962744320 * ν ^ (16:ℕ)) * h18 +
      (288909525440360448 * ν ^ (14:ℕ)) * h20 + (45133416765020160 * ν ^ (12:ℕ)) * h22 +
      (4770216588030720 * ν ^ (10:ℕ)) * h24 + (341747418814656 * ν ^ (8:ℕ)) * h26 + (16292042938576
      * ν ^ (6:ℕ)) * h28 + (491864777248 * ν ^ (4:ℕ)) * h30 + (8425381736 * ν ^ (2:ℕ)) * h32 +
      (61727048) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 11 pStarC11T5` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA11T5_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (11:ℕ) * pStarC11T5 (11 / 10 * ν + p) ν = pStarA11T5 p ν := by
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC11T5 pStarA11T5
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (44256669472999342080 * ν ^ (22:ℕ)) * h12 + (63870773105321312256 * ν ^ (20:ℕ))
      * h14 + (40086338637071646720 * ν ^ (18:ℕ)) * h16 + (14741728811552931840 * ν ^ (16:ℕ)) * h18
      + (3466914305284325376 * ν ^ (14:ℕ)) * h20 + (541601001180241920 * ν ^ (12:ℕ)) * h22 +
      (57242599056368640 * ν ^ (10:ℕ)) * h24 + (4100969025775872 * ν ^ (8:ℕ)) * h26 +
      (195504515262912 * ν ^ (6:ℕ)) * h28 + (5902377326976 * ν ^ (4:ℕ)) * h30 + (101104580832 * ν ^
      (2:ℕ)) * h32 + (740724576) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 11 pStarC11T6` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA11T6_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (11:ℕ) * pStarC11T6 (11 / 10 * ν + p) ν = pStarA11T6 p ν := by
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC11T6 pStarA11T6
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (199155012628497039360 * ν ^ (22:ℕ)) * h12 + (287418478973945905152 * ν ^
      (20:ℕ)) * h14 + (180388523866822410240 * ν ^ (18:ℕ)) * h16 + (66337779651988193280 * ν ^
      (16:ℕ)) * h18 + (15601114373779464192 * ν ^ (14:ℕ)) * h20 + (2437204505311088640 * ν ^ (12:ℕ))
      * h22 + (257591695753658880 * ν ^ (10:ℕ)) * h24 + (18454360615991424 * ν ^ (8:ℕ)) * h26 +
      (879770318683104 * ν ^ (6:ℕ)) * h28 + (26560697971392 * ν ^ (4:ℕ)) * h30 + (454970613744 * ν ^
      (2:ℕ)) * h32 + (3333260592) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 11 pStarC11T7` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA11T7_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (11:ℕ) * pStarC11T7 (11 / 10 * ν + p) ν = pStarA11T7 p ν := by
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC11T7 pStarA11T7
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (398310025256994078720 * ν ^ (22:ℕ)) * h12 + (574836957947891810304 * ν ^
      (20:ℕ)) * h14 + (360777047733644820480 * ν ^ (18:ℕ)) * h16 + (132675559303976386560 * ν ^
      (16:ℕ)) * h18 + (31202228747558928384 * ν ^ (14:ℕ)) * h20 + (4874409010622177280 * ν ^ (12:ℕ))
      * h22 + (515183391507317760 * ν ^ (10:ℕ)) * h24 + (36908721231982848 * ν ^ (8:ℕ)) * h26 +
      (1759540637366208 * ν ^ (6:ℕ)) * h28 + (53121395942784 * ν ^ (4:ℕ)) * h30 + (909941227488 * ν
      ^ (2:ℕ)) * h32 + (6666521184) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 11 pStarC11T8` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA11T8_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (11:ℕ) * pStarC11T8 (11 / 10 * ν + p) ν = pStarA11T8 p ν := by
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC11T8 pStarA11T8
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (298732518942745559040 * ν ^ (22:ℕ)) * h12 + (431127718460918857728 * ν ^
      (20:ℕ)) * h14 + (270582785800233615360 * ν ^ (18:ℕ)) * h16 + (99506669477982289920 * ν ^
      (16:ℕ)) * h18 + (23401671560669196288 * ν ^ (14:ℕ)) * h20 + (3655806757966632960 * ν ^ (12:ℕ))
      * h22 + (386387543630488320 * ν ^ (10:ℕ)) * h24 + (27681540923987136 * ν ^ (8:ℕ)) * h26 +
      (1319655478024656 * ν ^ (6:ℕ)) * h28 + (39841046957088 * ν ^ (4:ℕ)) * h30 + (682455920616 * ν
      ^ (2:ℕ)) * h32 + (4999890888) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`s ^ 11` times the coefficient of `u ^ 11` in `pStar`, at `s = 11/10 ν + p`**, expanded in
`p, ν` (`pStarA11T e`). -/
@[tmio M, powerlib_domain] theorem pStarA11_eq (p ν T : ℝ) :
    (11 / 10 * ν + p) ^ (11:ℕ) * (T ^ (4:ℕ) * pStarC11T4 (11 / 10 * ν + p) ν + T ^ (5:ℕ) *
        pStarC11T5 (11 / 10 * ν + p) ν + T ^ (6:ℕ) * pStarC11T6 (11 / 10 * ν + p) ν + T ^ (7:ℕ) *
        pStarC11T7 (11 / 10 * ν + p) ν + T ^ (8:ℕ) * pStarC11T8 (11 / 10 * ν + p) ν) = T ^ (4:ℕ) *
        pStarA11T4 p ν + T ^ (5:ℕ) * pStarA11T5 p ν + T ^ (6:ℕ) * pStarA11T6 p ν + T ^ (7:ℕ) *
        pStarA11T7 p ν + T ^ (8:ℕ) * pStarA11T8 p ν := by
  have h4 := pStarA11T4_eq p ν
  have h5 := pStarA11T5_eq p ν
  have h6 := pStarA11T6_eq p ν
  have h7 := pStarA11T7_eq p ν
  have h8 := pStarA11T8_eq p ν
  linear_combination T ^ (4:ℕ) * h4 + T ^ (5:ℕ) * h5 + T ^ (6:ℕ) * h6 + T ^ (7:ℕ) * h7 + T ^ (8:ℕ) *
      h8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 12 pStarC12T4` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA12T4_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (12:ℕ) * pStarC12T4 (11 / 10 * ν + p) ν = pStarA12T4 p ν := by
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC12T4 pStarA12T4
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (349867781589565440 * ν ^ (22:ℕ)) * h12 + (579417802936418304 * ν ^ (20:ℕ)) *
      h14 + (390242539126259712 * ν ^ (18:ℕ)) * h16 + (148839049214595072 * ν ^ (16:ℕ)) * h18 +
      (35592010222491648 * ν ^ (14:ℕ)) * h20 + (5594902536883968 * ν ^ (12:ℕ)) * h22 +
      (592212311527680 * ν ^ (10:ℕ)) * h24 + (42424041382768 * ν ^ (8:ℕ)) * h26 + (2022618175768 * ν
      ^ (6:ℕ)) * h28 + (61137958257 * ν ^ (4:ℕ)) * h30 + (1050038002 * ν ^ (2:ℕ)) * h32 + (7715881)
      * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 12 pStarC12T5` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA12T5_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (12:ℕ) * pStarC12T5 (11 / 10 * ν + p) ν = pStarA12T5 p ν := by
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC12T5 pStarA12T5
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (4198413379074785280 * ν ^ (22:ℕ)) * h12 + (6953013635237019648 * ν ^ (20:ℕ)) *
      h14 + (4682910469515116544 * ν ^ (18:ℕ)) * h16 + (1786068590575140864 * ν ^ (16:ℕ)) * h18 +
      (427104122669899776 * ν ^ (14:ℕ)) * h20 + (67138830442607616 * ν ^ (12:ℕ)) * h22 +
      (7106547738332160 * ν ^ (10:ℕ)) * h24 + (509088496593216 * ν ^ (8:ℕ)) * h26 + (24271418109216
      * ν ^ (6:ℕ)) * h28 + (733655499084 * ν ^ (4:ℕ)) * h30 + (12600456024 * ν ^ (2:ℕ)) * h32 +
      (92590572) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 12 pStarC12T6` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA12T6_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (12:ℕ) * pStarC12T6 (11 / 10 * ν + p) ν = pStarA12T6 p ν := by
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC12T6 pStarA12T6
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (18892860205836533760 * ν ^ (22:ℕ)) * h12 + (31288561358566588416 * ν ^ (20:ℕ))
      * h14 + (21073097112818024448 * ν ^ (18:ℕ)) * h16 + (8037308657588133888 * ν ^ (16:ℕ)) * h18 +
      (1921968552014548992 * ν ^ (14:ℕ)) * h20 + (302124736991734272 * ν ^ (12:ℕ)) * h22 +
      (31979464822494720 * ν ^ (10:ℕ)) * h24 + (2290898234669472 * ν ^ (8:ℕ)) * h26 +
      (109221381491472 * ν ^ (6:ℕ)) * h28 + (3301449745878 * ν ^ (4:ℕ)) * h30 + (56702052108 * ν ^
      (2:ℕ)) * h32 + (416657574) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 12 pStarC12T7` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA12T7_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (12:ℕ) * pStarC12T7 (11 / 10 * ν + p) ν = pStarA12T7 p ν := by
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC12T7 pStarA12T7
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (37785720411673067520 * ν ^ (22:ℕ)) * h12 + (62577122717133176832 * ν ^ (20:ℕ))
      * h14 + (42146194225636048896 * ν ^ (18:ℕ)) * h16 + (16074617315176267776 * ν ^ (16:ℕ)) * h18
      + (3843937104029097984 * ν ^ (14:ℕ)) * h20 + (604249473983468544 * ν ^ (12:ℕ)) * h22 +
      (63958929644989440 * ν ^ (10:ℕ)) * h24 + (4581796469338944 * ν ^ (8:ℕ)) * h26 +
      (218442762982944 * ν ^ (6:ℕ)) * h28 + (6602899491756 * ν ^ (4:ℕ)) * h30 + (113404104216 * ν ^
      (2:ℕ)) * h32 + (833315148) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `s ^ 12 pStarC12T8` at `s = 11/10 ν + p`. -/
@[tmio M, powerlib_domain] private theorem pStarA12T8_eq (p ν : ℝ) :
    (11 / 10 * ν + p) ^ (12:ℕ) * pStarC12T8 (11 / 10 * ν + p) ν = pStarA12T8 p ν := by
  have h12 := sPow12 p ν
  have h14 := sPow14 p ν
  have h16 := sPow16 p ν
  have h18 := sPow18 p ν
  have h20 := sPow20 p ν
  have h22 := sPow22 p ν
  have h24 := sPow24 p ν
  have h26 := sPow26 p ν
  have h28 := sPow28 p ν
  have h30 := sPow30 p ν
  have h32 := sPow32 p ν
  have h34 := sPow34 p ν
  unfold pStarC12T8 pStarA12T8
  generalize hs : 11 / 10 * ν + p = s at *
  linear_combination (28339290308754800640 * ν ^ (22:ℕ)) * h12 + (46932842037849882624 * ν ^ (20:ℕ))
      * h14 + (31609645669227036672 * ν ^ (18:ℕ)) * h16 + (12055962986382200832 * ν ^ (16:ℕ)) * h18
      + (2882952828021823488 * ν ^ (14:ℕ)) * h20 + (453187105487601408 * ν ^ (12:ℕ)) * h22 +
      (47969197233742080 * ν ^ (10:ℕ)) * h24 + (3436347352004208 * ν ^ (8:ℕ)) * h26 +
      (163832072237208 * ν ^ (6:ℕ)) * h28 + (4952174618817 * ν ^ (4:ℕ)) * h30 + (85053078162 * ν ^
      (2:ℕ)) * h32 + (624986361) * h34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`s ^ 12` times the coefficient of `u ^ 12` in `pStar`, at `s = 11/10 ν + p`**, expanded in
`p, ν` (`pStarA12T e`). -/
@[tmio M, powerlib_domain] theorem pStarA12_eq (p ν T : ℝ) :
    (11 / 10 * ν + p) ^ (12:ℕ) * (T ^ (4:ℕ) * pStarC12T4 (11 / 10 * ν + p) ν + T ^ (5:ℕ) *
        pStarC12T5 (11 / 10 * ν + p) ν + T ^ (6:ℕ) * pStarC12T6 (11 / 10 * ν + p) ν + T ^ (7:ℕ) *
        pStarC12T7 (11 / 10 * ν + p) ν + T ^ (8:ℕ) * pStarC12T8 (11 / 10 * ν + p) ν) = T ^ (4:ℕ) *
        pStarA12T4 p ν + T ^ (5:ℕ) * pStarA12T5 p ν + T ^ (6:ℕ) * pStarA12T6 p ν + T ^ (7:ℕ) *
        pStarA12T7 p ν + T ^ (8:ℕ) * pStarA12T8 p ν := by
  have h4 := pStarA12T4_eq p ν
  have h5 := pStarA12T5_eq p ν
  have h6 := pStarA12T6_eq p ν
  have h7 := pStarA12T7_eq p ν
  have h8 := pStarA12T8_eq p ν
  linear_combination T ^ (4:ℕ) * h4 + T ^ (5:ℕ) * h5 + T ^ (6:ℕ) * h6 + T ^ (7:ℕ) * h7 + T ^ (8:ℕ) *
      h8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `pStar` as a polynomial in `u`. -/
@[tmio M, powerlib_domain] private theorem pStar_split (s u ν T : ℝ) :
    pStar s u ν T = (pStarC0T0 s ν + T * pStarC0T1 s ν + T ^ (2:ℕ) * pStarC0T2 s ν + T ^ (3:ℕ) *
        pStarC0T3 s ν + T ^ (4:ℕ) * pStarC0T4 s ν + T ^ (5:ℕ) * pStarC0T5 s ν + T ^ (6:ℕ) *
        pStarC0T6 s ν + T ^ (7:ℕ) * pStarC0T7 s ν + T ^ (8:ℕ) * pStarC0T8 s ν) + u * (pStarC1T0 s ν
        + T * pStarC1T1 s ν + T ^ (2:ℕ) * pStarC1T2 s ν + T ^ (3:ℕ) * pStarC1T3 s ν + T ^ (4:ℕ) *
        pStarC1T4 s ν + T ^ (5:ℕ) * pStarC1T5 s ν + T ^ (6:ℕ) * pStarC1T6 s ν + T ^ (7:ℕ) *
        pStarC1T7 s ν + T ^ (8:ℕ) * pStarC1T8 s ν) + u ^ (2:ℕ) * (pStarC2T0 s ν + T * pStarC2T1 s ν
        + T ^ (2:ℕ) * pStarC2T2 s ν + T ^ (3:ℕ) * pStarC2T3 s ν + T ^ (4:ℕ) * pStarC2T4 s ν + T ^
        (5:ℕ) * pStarC2T5 s ν + T ^ (6:ℕ) * pStarC2T6 s ν + T ^ (7:ℕ) * pStarC2T7 s ν + T ^ (8:ℕ) *
        pStarC2T8 s ν) + u ^ (3:ℕ) * (pStarC3T0 s ν + T * pStarC3T1 s ν + T ^ (2:ℕ) * pStarC3T2 s ν
        + T ^ (3:ℕ) * pStarC3T3 s ν + T ^ (4:ℕ) * pStarC3T4 s ν + T ^ (5:ℕ) * pStarC3T5 s ν + T ^
        (6:ℕ) * pStarC3T6 s ν + T ^ (7:ℕ) * pStarC3T7 s ν + T ^ (8:ℕ) * pStarC3T8 s ν) + u ^ (4:ℕ) *
        (pStarC4T0 s ν + T * pStarC4T1 s ν + T ^ (2:ℕ) * pStarC4T2 s ν + T ^ (3:ℕ) * pStarC4T3 s ν +
        T ^ (4:ℕ) * pStarC4T4 s ν + T ^ (5:ℕ) * pStarC4T5 s ν + T ^ (6:ℕ) * pStarC4T6 s ν + T ^
        (7:ℕ) * pStarC4T7 s ν + T ^ (8:ℕ) * pStarC4T8 s ν) + u ^ (5:ℕ) * (T * pStarC5T1 s ν + T ^
        (2:ℕ) * pStarC5T2 s ν + T ^ (3:ℕ) * pStarC5T3 s ν + T ^ (4:ℕ) * pStarC5T4 s ν + T ^ (5:ℕ) *
        pStarC5T5 s ν + T ^ (6:ℕ) * pStarC5T6 s ν + T ^ (7:ℕ) * pStarC5T7 s ν + T ^ (8:ℕ) *
        pStarC5T8 s ν) + u ^ (6:ℕ) * (T * pStarC6T1 s ν + T ^ (2:ℕ) * pStarC6T2 s ν + T ^ (3:ℕ) *
        pStarC6T3 s ν + T ^ (4:ℕ) * pStarC6T4 s ν + T ^ (5:ℕ) * pStarC6T5 s ν + T ^ (6:ℕ) *
        pStarC6T6 s ν + T ^ (7:ℕ) * pStarC6T7 s ν + T ^ (8:ℕ) * pStarC6T8 s ν) + u ^ (7:ℕ) * (T ^
        (2:ℕ) * pStarC7T2 s ν + T ^ (3:ℕ) * pStarC7T3 s ν + T ^ (4:ℕ) * pStarC7T4 s ν + T ^ (5:ℕ) *
        pStarC7T5 s ν + T ^ (6:ℕ) * pStarC7T6 s ν + T ^ (7:ℕ) * pStarC7T7 s ν + T ^ (8:ℕ) *
        pStarC7T8 s ν) + u ^ (8:ℕ) * (T ^ (2:ℕ) * pStarC8T2 s ν + T ^ (3:ℕ) * pStarC8T3 s ν + T ^
        (4:ℕ) * pStarC8T4 s ν + T ^ (5:ℕ) * pStarC8T5 s ν + T ^ (6:ℕ) * pStarC8T6 s ν + T ^ (7:ℕ) *
        pStarC8T7 s ν + T ^ (8:ℕ) * pStarC8T8 s ν) + u ^ (9:ℕ) * (T ^ (3:ℕ) * pStarC9T3 s ν + T ^
        (4:ℕ) * pStarC9T4 s ν + T ^ (5:ℕ) * pStarC9T5 s ν + T ^ (6:ℕ) * pStarC9T6 s ν + T ^ (7:ℕ) *
        pStarC9T7 s ν + T ^ (8:ℕ) * pStarC9T8 s ν) + u ^ (10:ℕ) * (T ^ (3:ℕ) * pStarC10T3 s ν + T ^
        (4:ℕ) * pStarC10T4 s ν + T ^ (5:ℕ) * pStarC10T5 s ν + T ^ (6:ℕ) * pStarC10T6 s ν + T ^ (7:ℕ)
        * pStarC10T7 s ν + T ^ (8:ℕ) * pStarC10T8 s ν) + u ^ (11:ℕ) * (T ^ (4:ℕ) * pStarC11T4 s ν +
        T ^ (5:ℕ) * pStarC11T5 s ν + T ^ (6:ℕ) * pStarC11T6 s ν + T ^ (7:ℕ) * pStarC11T7 s ν + T ^
        (8:ℕ) * pStarC11T8 s ν) + u ^ (12:ℕ) * (T ^ (4:ℕ) * pStarC12T4 s ν + T ^ (5:ℕ) * pStarC12T5
        s ν + T ^ (6:ℕ) * pStarC12T6 s ν + T ^ (7:ℕ) * pStarC12T7 s ν + T ^ (8:ℕ) * pStarC12T8 s ν)
        := by
  unfold pStar pStarPart0 pStarPart1 pStarPart2 pStarPart3 pStarPart4 pStarRest0 pStarRest1
      pStarRest2 pStarC0T0 pStarC0T1 pStarC0T2 pStarC0T3 pStarC0T4 pStarC0T5 pStarC0T6 pStarC0T7
      pStarC0T8 pStarC1T0 pStarC1T1 pStarC1T2 pStarC1T3 pStarC1T4 pStarC1T5 pStarC1T6 pStarC1T7
      pStarC1T8 pStarC2T0 pStarC2T1 pStarC2T2 pStarC2T3 pStarC2T4 pStarC2T5 pStarC2T6 pStarC2T7
      pStarC2T8 pStarC3T0 pStarC3T1 pStarC3T2 pStarC3T3 pStarC3T4 pStarC3T5 pStarC3T6 pStarC3T7
      pStarC3T8 pStarC4T0 pStarC4T1 pStarC4T2 pStarC4T3 pStarC4T4 pStarC4T5 pStarC4T6 pStarC4T7
      pStarC4T8 pStarC5T1 pStarC5T2 pStarC5T3 pStarC5T4 pStarC5T5 pStarC5T6 pStarC5T7 pStarC5T8
      pStarC6T1 pStarC6T2 pStarC6T3 pStarC6T4 pStarC6T5 pStarC6T6 pStarC6T7 pStarC6T8 pStarC7T2
      pStarC7T3 pStarC7T4 pStarC7T5 pStarC7T6 pStarC7T7 pStarC7T8 pStarC8T2 pStarC8T3 pStarC8T4
      pStarC8T5 pStarC8T6 pStarC8T7 pStarC8T8 pStarC9T3 pStarC9T4 pStarC9T5 pStarC9T6 pStarC9T7
      pStarC9T8 pStarC10T3 pStarC10T4 pStarC10T5 pStarC10T6 pStarC10T7 pStarC10T8 pStarC11T4
      pStarC11T5 pStarC11T6 pStarC11T7 pStarC11T8 pStarC12T4 pStarC12T5 pStarC12T6 pStarC12T7
      pStarC12T8
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
/-- `(1 + w) ^ 12 pStar` at `s = 11/10 ν + p`, `u (1 + w) = −s w`, in the coefficients
`pStarA b T e` (`pStar_subst` expands it). -/
@[tmio M, powerlib_domain] theorem pStar_subst_coeff (p w u ν T : ℝ)
    (hu : u * (1 + w) = -((11 / 10 * ν + p) * w)) :
    (1 + w) ^ (12:ℕ) * pStar (11 / 10 * ν + p) u ν T = (-w) ^ (0:ℕ) * (1 + w) ^ (12:ℕ) * (pStarA0T0
        p ν + T * pStarA0T1 p ν + T ^ (2:ℕ) * pStarA0T2 p ν + T ^ (3:ℕ) * pStarA0T3 p ν + T ^ (4:ℕ)
        * pStarA0T4 p ν + T ^ (5:ℕ) * pStarA0T5 p ν + T ^ (6:ℕ) * pStarA0T6 p ν + T ^ (7:ℕ) *
        pStarA0T7 p ν + T ^ (8:ℕ) * pStarA0T8 p ν) + (-w) ^ (1:ℕ) * (1 + w) ^ (11:ℕ) * (pStarA1T0 p
        ν + T * pStarA1T1 p ν + T ^ (2:ℕ) * pStarA1T2 p ν + T ^ (3:ℕ) * pStarA1T3 p ν + T ^ (4:ℕ) *
        pStarA1T4 p ν + T ^ (5:ℕ) * pStarA1T5 p ν + T ^ (6:ℕ) * pStarA1T6 p ν + T ^ (7:ℕ) *
        pStarA1T7 p ν + T ^ (8:ℕ) * pStarA1T8 p ν) + (-w) ^ (2:ℕ) * (1 + w) ^ (10:ℕ) * (pStarA2T0 p
        ν + T * pStarA2T1 p ν + T ^ (2:ℕ) * pStarA2T2 p ν + T ^ (3:ℕ) * pStarA2T3 p ν + T ^ (4:ℕ) *
        pStarA2T4 p ν + T ^ (5:ℕ) * pStarA2T5 p ν + T ^ (6:ℕ) * pStarA2T6 p ν + T ^ (7:ℕ) *
        pStarA2T7 p ν + T ^ (8:ℕ) * pStarA2T8 p ν) + (-w) ^ (3:ℕ) * (1 + w) ^ (9:ℕ) * (pStarA3T0 p ν
        + T * pStarA3T1 p ν + T ^ (2:ℕ) * pStarA3T2 p ν + T ^ (3:ℕ) * pStarA3T3 p ν + T ^ (4:ℕ) *
        pStarA3T4 p ν + T ^ (5:ℕ) * pStarA3T5 p ν + T ^ (6:ℕ) * pStarA3T6 p ν + T ^ (7:ℕ) *
        pStarA3T7 p ν + T ^ (8:ℕ) * pStarA3T8 p ν) + (-w) ^ (4:ℕ) * (1 + w) ^ (8:ℕ) * (pStarA4T0 p ν
        + T * pStarA4T1 p ν + T ^ (2:ℕ) * pStarA4T2 p ν + T ^ (3:ℕ) * pStarA4T3 p ν + T ^ (4:ℕ) *
        pStarA4T4 p ν + T ^ (5:ℕ) * pStarA4T5 p ν + T ^ (6:ℕ) * pStarA4T6 p ν + T ^ (7:ℕ) *
        pStarA4T7 p ν + T ^ (8:ℕ) * pStarA4T8 p ν) + (-w) ^ (5:ℕ) * (1 + w) ^ (7:ℕ) * (T * pStarA5T1
        p ν + T ^ (2:ℕ) * pStarA5T2 p ν + T ^ (3:ℕ) * pStarA5T3 p ν + T ^ (4:ℕ) * pStarA5T4 p ν + T
        ^ (5:ℕ) * pStarA5T5 p ν + T ^ (6:ℕ) * pStarA5T6 p ν + T ^ (7:ℕ) * pStarA5T7 p ν + T ^ (8:ℕ)
        * pStarA5T8 p ν) + (-w) ^ (6:ℕ) * (1 + w) ^ (6:ℕ) * (T * pStarA6T1 p ν + T ^ (2:ℕ) *
        pStarA6T2 p ν + T ^ (3:ℕ) * pStarA6T3 p ν + T ^ (4:ℕ) * pStarA6T4 p ν + T ^ (5:ℕ) *
        pStarA6T5 p ν + T ^ (6:ℕ) * pStarA6T6 p ν + T ^ (7:ℕ) * pStarA6T7 p ν + T ^ (8:ℕ) *
        pStarA6T8 p ν) + (-w) ^ (7:ℕ) * (1 + w) ^ (5:ℕ) * (T ^ (2:ℕ) * pStarA7T2 p ν + T ^ (3:ℕ) *
        pStarA7T3 p ν + T ^ (4:ℕ) * pStarA7T4 p ν + T ^ (5:ℕ) * pStarA7T5 p ν + T ^ (6:ℕ) *
        pStarA7T6 p ν + T ^ (7:ℕ) * pStarA7T7 p ν + T ^ (8:ℕ) * pStarA7T8 p ν) + (-w) ^ (8:ℕ) * (1 +
        w) ^ (4:ℕ) * (T ^ (2:ℕ) * pStarA8T2 p ν + T ^ (3:ℕ) * pStarA8T3 p ν + T ^ (4:ℕ) * pStarA8T4
        p ν + T ^ (5:ℕ) * pStarA8T5 p ν + T ^ (6:ℕ) * pStarA8T6 p ν + T ^ (7:ℕ) * pStarA8T7 p ν + T
        ^ (8:ℕ) * pStarA8T8 p ν) + (-w) ^ (9:ℕ) * (1 + w) ^ (3:ℕ) * (T ^ (3:ℕ) * pStarA9T3 p ν + T ^
        (4:ℕ) * pStarA9T4 p ν + T ^ (5:ℕ) * pStarA9T5 p ν + T ^ (6:ℕ) * pStarA9T6 p ν + T ^ (7:ℕ) *
        pStarA9T7 p ν + T ^ (8:ℕ) * pStarA9T8 p ν) + (-w) ^ (10:ℕ) * (1 + w) ^ (2:ℕ) * (T ^ (3:ℕ) *
        pStarA10T3 p ν + T ^ (4:ℕ) * pStarA10T4 p ν + T ^ (5:ℕ) * pStarA10T5 p ν + T ^ (6:ℕ) *
        pStarA10T6 p ν + T ^ (7:ℕ) * pStarA10T7 p ν + T ^ (8:ℕ) * pStarA10T8 p ν) + (-w) ^ (11:ℕ) *
        (1 + w) ^ (1:ℕ) * (T ^ (4:ℕ) * pStarA11T4 p ν + T ^ (5:ℕ) * pStarA11T5 p ν + T ^ (6:ℕ) *
        pStarA11T6 p ν + T ^ (7:ℕ) * pStarA11T7 p ν + T ^ (8:ℕ) * pStarA11T8 p ν) + (-w) ^ (12:ℕ) *
        (1 + w) ^ (0:ℕ) * (T ^ (4:ℕ) * pStarA12T4 p ν + T ^ (5:ℕ) * pStarA12T5 p ν + T ^ (6:ℕ) *
        pStarA12T6 p ν + T ^ (7:ℕ) * pStarA12T7 p ν + T ^ (8:ℕ) * pStarA12T8 p ν) := by
  have hb0 := pow_subst u w (11 / 10 * ν + p) 0 12 hu
  have hA0 := pStarA0_eq p ν T
  have hb1 := pow_subst u w (11 / 10 * ν + p) 1 11 hu
  have hA1 := pStarA1_eq p ν T
  have hb2 := pow_subst u w (11 / 10 * ν + p) 2 10 hu
  have hA2 := pStarA2_eq p ν T
  have hb3 := pow_subst u w (11 / 10 * ν + p) 3 9 hu
  have hA3 := pStarA3_eq p ν T
  have hb4 := pow_subst u w (11 / 10 * ν + p) 4 8 hu
  have hA4 := pStarA4_eq p ν T
  have hb5 := pow_subst u w (11 / 10 * ν + p) 5 7 hu
  have hA5 := pStarA5_eq p ν T
  have hb6 := pow_subst u w (11 / 10 * ν + p) 6 6 hu
  have hA6 := pStarA6_eq p ν T
  have hb7 := pow_subst u w (11 / 10 * ν + p) 7 5 hu
  have hA7 := pStarA7_eq p ν T
  have hb8 := pow_subst u w (11 / 10 * ν + p) 8 4 hu
  have hA8 := pStarA8_eq p ν T
  have hb9 := pow_subst u w (11 / 10 * ν + p) 9 3 hu
  have hA9 := pStarA9_eq p ν T
  have hb10 := pow_subst u w (11 / 10 * ν + p) 10 2 hu
  have hA10 := pStarA10_eq p ν T
  have hb11 := pow_subst u w (11 / 10 * ν + p) 11 1 hu
  have hA11 := pStarA11_eq p ν T
  have hb12 := pow_subst u w (11 / 10 * ν + p) 12 0 hu
  have hA12 := pStarA12_eq p ν T
  rw [pStar_split]
  generalize 11 / 10 * ν + p = s at *
  linear_combination (pStarC0T0 s ν + T * pStarC0T1 s ν + T ^ (2:ℕ) * pStarC0T2 s ν + T ^ (3:ℕ) *
      pStarC0T3 s ν + T ^ (4:ℕ) * pStarC0T4 s ν + T ^ (5:ℕ) * pStarC0T5 s ν + T ^ (6:ℕ) * pStarC0T6
      s ν + T ^ (7:ℕ) * pStarC0T7 s ν + T ^ (8:ℕ) * pStarC0T8 s ν) * hb0 + (pStarC1T0 s ν + T *
      pStarC1T1 s ν + T ^ (2:ℕ) * pStarC1T2 s ν + T ^ (3:ℕ) * pStarC1T3 s ν + T ^ (4:ℕ) * pStarC1T4
      s ν + T ^ (5:ℕ) * pStarC1T5 s ν + T ^ (6:ℕ) * pStarC1T6 s ν + T ^ (7:ℕ) * pStarC1T7 s ν + T ^
      (8:ℕ) * pStarC1T8 s ν) * hb1 + (pStarC2T0 s ν + T * pStarC2T1 s ν + T ^ (2:ℕ) * pStarC2T2 s ν
      + T ^ (3:ℕ) * pStarC2T3 s ν + T ^ (4:ℕ) * pStarC2T4 s ν + T ^ (5:ℕ) * pStarC2T5 s ν + T ^
      (6:ℕ) * pStarC2T6 s ν + T ^ (7:ℕ) * pStarC2T7 s ν + T ^ (8:ℕ) * pStarC2T8 s ν) * hb2 +
      (pStarC3T0 s ν + T * pStarC3T1 s ν + T ^ (2:ℕ) * pStarC3T2 s ν + T ^ (3:ℕ) * pStarC3T3 s ν + T
      ^ (4:ℕ) * pStarC3T4 s ν + T ^ (5:ℕ) * pStarC3T5 s ν + T ^ (6:ℕ) * pStarC3T6 s ν + T ^ (7:ℕ) *
      pStarC3T7 s ν + T ^ (8:ℕ) * pStarC3T8 s ν) * hb3 + (pStarC4T0 s ν + T * pStarC4T1 s ν + T ^
      (2:ℕ) * pStarC4T2 s ν + T ^ (3:ℕ) * pStarC4T3 s ν + T ^ (4:ℕ) * pStarC4T4 s ν + T ^ (5:ℕ) *
      pStarC4T5 s ν + T ^ (6:ℕ) * pStarC4T6 s ν + T ^ (7:ℕ) * pStarC4T7 s ν + T ^ (8:ℕ) * pStarC4T8
      s ν) * hb4 + (T * pStarC5T1 s ν + T ^ (2:ℕ) * pStarC5T2 s ν + T ^ (3:ℕ) * pStarC5T3 s ν + T ^
      (4:ℕ) * pStarC5T4 s ν + T ^ (5:ℕ) * pStarC5T5 s ν + T ^ (6:ℕ) * pStarC5T6 s ν + T ^ (7:ℕ) *
      pStarC5T7 s ν + T ^ (8:ℕ) * pStarC5T8 s ν) * hb5 + (T * pStarC6T1 s ν + T ^ (2:ℕ) * pStarC6T2
      s ν + T ^ (3:ℕ) * pStarC6T3 s ν + T ^ (4:ℕ) * pStarC6T4 s ν + T ^ (5:ℕ) * pStarC6T5 s ν + T ^
      (6:ℕ) * pStarC6T6 s ν + T ^ (7:ℕ) * pStarC6T7 s ν + T ^ (8:ℕ) * pStarC6T8 s ν) * hb6 + (T ^
      (2:ℕ) * pStarC7T2 s ν + T ^ (3:ℕ) * pStarC7T3 s ν + T ^ (4:ℕ) * pStarC7T4 s ν + T ^ (5:ℕ) *
      pStarC7T5 s ν + T ^ (6:ℕ) * pStarC7T6 s ν + T ^ (7:ℕ) * pStarC7T7 s ν + T ^ (8:ℕ) * pStarC7T8
      s ν) * hb7 + (T ^ (2:ℕ) * pStarC8T2 s ν + T ^ (3:ℕ) * pStarC8T3 s ν + T ^ (4:ℕ) * pStarC8T4 s
      ν + T ^ (5:ℕ) * pStarC8T5 s ν + T ^ (6:ℕ) * pStarC8T6 s ν + T ^ (7:ℕ) * pStarC8T7 s ν + T ^
      (8:ℕ) * pStarC8T8 s ν) * hb8 + (T ^ (3:ℕ) * pStarC9T3 s ν + T ^ (4:ℕ) * pStarC9T4 s ν + T ^
      (5:ℕ) * pStarC9T5 s ν + T ^ (6:ℕ) * pStarC9T6 s ν + T ^ (7:ℕ) * pStarC9T7 s ν + T ^ (8:ℕ) *
      pStarC9T8 s ν) * hb9 + (T ^ (3:ℕ) * pStarC10T3 s ν + T ^ (4:ℕ) * pStarC10T4 s ν + T ^ (5:ℕ) *
      pStarC10T5 s ν + T ^ (6:ℕ) * pStarC10T6 s ν + T ^ (7:ℕ) * pStarC10T7 s ν + T ^ (8:ℕ) *
      pStarC10T8 s ν) * hb10 + (T ^ (4:ℕ) * pStarC11T4 s ν + T ^ (5:ℕ) * pStarC11T5 s ν + T ^ (6:ℕ)
      * pStarC11T6 s ν + T ^ (7:ℕ) * pStarC11T7 s ν + T ^ (8:ℕ) * pStarC11T8 s ν) * hb11 + (T ^
      (4:ℕ) * pStarC12T4 s ν + T ^ (5:ℕ) * pStarC12T5 s ν + T ^ (6:ℕ) * pStarC12T6 s ν + T ^ (7:ℕ) *
      pStarC12T7 s ν + T ^ (8:ℕ) * pStarC12T8 s ν) * hb12 + (-w) ^ (0:ℕ) * (1 + w) ^ (12:ℕ) * hA0 +
      (-w) ^ (1:ℕ) * (1 + w) ^ (11:ℕ) * hA1 + (-w) ^ (2:ℕ) * (1 + w) ^ (10:ℕ) * hA2 + (-w) ^ (3:ℕ) *
      (1 + w) ^ (9:ℕ) * hA3 + (-w) ^ (4:ℕ) * (1 + w) ^ (8:ℕ) * hA4 + (-w) ^ (5:ℕ) * (1 + w) ^ (7:ℕ)
      * hA5 + (-w) ^ (6:ℕ) * (1 + w) ^ (6:ℕ) * hA6 + (-w) ^ (7:ℕ) * (1 + w) ^ (5:ℕ) * hA7 + (-w) ^
      (8:ℕ) * (1 + w) ^ (4:ℕ) * hA8 + (-w) ^ (9:ℕ) * (1 + w) ^ (3:ℕ) * hA9 + (-w) ^ (10:ℕ) * (1 + w)
      ^ (2:ℕ) * hA10 + (-w) ^ (11:ℕ) * (1 + w) ^ (1:ℕ) * hA11 + (-w) ^ (12:ℕ) * (1 + w) ^ (0:ℕ) *
      hA12

end HarmTwoSign

end powerlib.Synchronous.OneAxisFieldPumped
