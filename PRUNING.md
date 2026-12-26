# Source pruning for the nodal width proof

The full project uses OpenAI [math, revision 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI) through the [CRX package, revision 5963ea6](https://github.com/max-otc/crx-erdos-782/tree/5963ea671c48632623a740ffb9e18551007b6729). The arithmetic and analytic proof sources were combined in one project on Lean 4.35.0 before measurement. The frozen input is identified by [the full file hashes](tools/full.sha256). The CRX edits are documented in [PATCHES.md](vendor/OAI/PATCHES.md). The subsequent port is recorded in [mathlib-435.patch](mathlib-435.patch).

## What was measured

| Source | Full files | Kept files | Full lines | Reached lines | Kept lines | Full commands | Reached commands | Kept commands |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| OpenAI | 521 | 481 | 111,449 | 62,990 | 91,959 | 11,290 | 8,393 | 8,534 |
| P256 modules | 47 | 47 | 17,779 | 13,448 | 15,480 | 762 | 698 | 698 |
| Short arcs | 7 | 7 | 808 | 633 | 808 | 65 | 61 | 65 |
| CRX interface | 1 | 1 | 10 | 3 | 10 | 1 | 1 | 1 |
| Solution | 1 | 1 | 20 | 6 | 20 | 2 | 2 | 2 |
| Challenge | 1 | 1 | 108 | 0 | 108 | 0 | 0 | 0 |
| Total | 578 | 538 | 130,174 | 77,080 | 108,385 | 12,120 | 9,155 | 9,300 |

Each line count refers to physical source lines. The reached column counts the union of complete source ranges for declarations used by the two proofs, including attached documentation. The full and kept columns also include imports, whitespace, comments, namespaces, variables, attributes and notation. A command is an outermost source declaration reported by Lean. Nested fields, constructors and generated helper declarations share the outer range. The independent Challenge is deliberately outside the two proofs, so its commands are excluded from all command counts.

The audit exported 22,959 distinct project constant names. The two targets reach 14,315 of them. The 9,155 reached declaration commands and 145 additional elaboration commands are listed below. A proof term may omit a command that the original source still needs, such as a simplification lemma whose conclusion reduces by definition, a coercion or a tactic implementation. These numbers describe this particular source reduction. No minimality claim is made.

## How to reproduce it

From this checkout, supply the path to the separate unpruned project matching `tools/full.sha256`. Build that project's `Solution` target first. The destination must be a fresh path outside the unpruned project. The tool uses the Python standard library and runs Lean in the unpruned project.

```bash
(cd ../full && lake build Solution)
uv run --offline --no-project python -B tools/reproduce.py ../full ../reproduced
(cd ../reproduced/source && lake build)
(cd vendor && sha256sum --quiet -c OAI/SHA256SUMS)
```

The generated `source/` contains the reduced Lean and Lake project, the vendored notices, hashes, patch and comparator configuration. Repository documents, license at the root and audit tooling stay in this checkout. The command also writes `measurement.tsv` and `owners.tsv` next to `source/`. The former gives module, reachability, kind, name, location and project dependencies. The latter associates each reached constant, including helpers, with a file and an inclusive line interval. To replay a saved measurement, pass `--reuse PATH`. The script checks the hashes of all inputs and outputs, and verifies that the complete bytes of each retained source range survive, including proofs.

1. The Lean program embedded in [reproduce.py](tools/reproduce.py) loads the full Solution with private proof bodies visible. Starting at `P256.conjecture1` and `P256.cg_implies_conjecture1`, it follows types, values, constructor families and recursor rules. It stops at external libraries and the Lean runtime.
2. Lean's declaration ranges locate source commands. For generated names without ranges, the program follows the longest matching parent name, also looking through private prefixes and across modules. When a project module generates a helper for an external definition with no project range, the program attributes its use to the closest referring command. Multiple emissions of a single generated name count once.
3. [support.txt](tools/support.txt) records source positions restored during elaboration tests and the diagonal bound tactic implementation. The program also keeps syntax support and closes these commands under their proof dependencies. [scopes.txt](tools/scopes.txt) lists unused surrounding material removed with the declarations, including empty notation or parameter blocks and obsolete module summaries. Neither the Challenge nor the target statements are pruned.
4. The program bypasses modules left without retained commands by expanding their imports and preserving the relevant import visibility. It marks modified OpenAI files, recomputes [their hashes](vendor/OAI/SHA256SUMS) and checks [the resulting source manifest](tools/compact.sha256). [SHA256SUMS.full](vendor/OAI/SHA256SUMS.full) describes the unpruned, ported sources. [SHA256SUMS.upstream](vendor/OAI/SHA256SUMS.upstream) describes CRX's input to that port.

## Retained commands by original file

Line numbers are inclusive in the full source snapshot. `D` denotes a command reached by a proof and `E` denotes additional support for elaboration. A line with several names denotes one source declaration that generates several constants. The checked Challenge file is retained in full. An omitted file contributes no retained command. Module introductions in the vendored sources describe their original context.

### `AllRadii.lean`

```text
D 10-22 ShortArc.small_radius
D 24-45 ShortArc.conjecture_12_1
```

### `ArcGeometry.lean`

```text
E 13-13 ShortArc._aux_ArcGeometry___macroRules__private_ArcGeometry_0_ShortArc_termιℂ_1 ShortArc._aux_ArcGeometry___unexpand_GaussianInt_toComplex_1 ShortArc.termιℂ
D 15-17 ShortArc.OnArc
D 19-22 ShortArc.UniformBound
D 24-24 ShortArc.CillerueloGranville
D 26-30 ShortArc.OnArc.radius
D 32-54 ShortArc.OnArc.chord
D 56-68 ShortArc.box_bound
```

### `ChordData.lean`

```text
D 12-23 ShortArc.Rational.Sample ShortArc.Rational.Sample.L ShortArc.Rational.Sample.casesOn ShortArc.Rational.Sample.close ShortArc.Rational.Sample.denom ShortArc.Rational.Sample.mk ShortArc.Rational.Sample.mk.noConfusion ShortArc.Rational.Sample.noConfusion ShortArc.Rational.Sample.pos ShortArc.Rational.Sample.r ShortArc.Rational.Sample.rec ShortArc.Rational.Sample.recOn ShortArc.Rational.Sample.square ShortArc.Rational.Sample.x ShortArc.Rational.Sample.xlt ShortArc.Rational.Sample.xpos
D 25-25 ShortArc.Rational.Sample.H
D 27-31 ShortArc.Rational.Obstruction
D 33-33 ShortArc.Rational.RationalBound
```

### `ChordGeometry.lean`

```text
E 12-12 ShortArc.Rational._aux_ChordGeometry___macroRules__private_ChordGeometry_0_ShortArc_Rational_termιℂ_1 ShortArc.Rational._aux_ChordGeometry___unexpand_GaussianInt_toComplex_1 ShortArc.Rational.termιℂ
D 14-14 ShortArc.Rational.denom
D 16-16 ShortArc.Rational.dist
D 18-18 ShortArc.Rational.cross
D 20-23 ShortArc.Rational.denom_eq
D 25-29 ShortArc.Rational.same_norm
E 31-31 ShortArc.Rational.sub_re
E 32-32 ShortArc.Rational.sub_im
D 34-39 ShortArc.Rational.area_identity
D 41-48 ShortArc.Rational.dist_square
D 50-54 ShortArc.Rational.dist_integral
D 56-79 ShortArc.Rational.recover
D 81-92 ShortArc.Rational.image_card
D 94-129 ShortArc.Rational.dist_small
D 131-172 ShortArc.Rational.grid_bound
D 174-192 ShortArc.Rational.of_rational_bound
```

### `ChordLocal.lean`

```text
D 19-19 ShortArc.Rational.Chart
D 22-23 ShortArc.Rational.out
D 25-25 ShortArc.Rational.jacVal
D 27-28 ShortArc.Rational.x_ne
D 30-31 ShortArc.Rational.x_ne_one
D 33-36 ShortArc.Rational.r_ne
D 38-42 ShortArc.Rational.out_ne
D 44-44 ShortArc.Rational.L_ne
D 46-50 ShortArc.Rational.log_arch
D 52-54 ShortArc.Rational.L_arch
D 56-57 ShortArc.Rational.L_fin
D 59-67 ShortArc.Rational.coord_fin
D 69-86 ShortArc.Rational.height_le
D 88-95 ShortArc.Rational.log_square
D 97-98 ShortArc.Rational.fee
D 100-104 ShortArc.Rational.log_jac
D 106-107 ShortArc.Rational.best
D 109-113 ShortArc.Rational.best_le
D 115-116 ShortArc.Rational.credit
D 118-121 ShortArc.Rational.credit_nonneg
D 123-130 ShortArc.Rational.log_step
D 132-152 ShortArc.Rational.neutral
D 154-176 ShortArc.Rational.finite_cost
D 178-203 ShortArc.Rational.place_choice
D 205-217 ShortArc.Rational.lower
```

### `ChordObstruction.lean`

```text
D 27-28 ShortArc.Rational.Generic
D 30-66 ShortArc.Rational.generic_scale
D 70-70 ShortArc.Rational.t
D 72-93 ShortArc.Rational.independent
D 95-107 ShortArc.Rational.out_q
D 109-118 ShortArc.Rational.jac_q
D 120-159 ShortArc.Rational.make_menu
D 161-177 ShortArc.Rational.rational_bound
```

### `P232.lean`

```text
D 11-12 ShortArc.cilleruelo_granville
D 14-20 ShortArc.short_arcs
D 22-62 ShortArc.integer_pairs
```

### `P256/Assembly.lean`

```text
D 24-26 P256.Assembly.omX
D 28-29 P256.Assembly.omY
D 31-33 P256.Assembly.packet
D 35-63 P256.Assembly.ClaimI
D 65-79 P256.Assembly.ClaimII
D 83-220 P256.Assembly.assembly
```

### `P256/AssemblyAux.lean`

```text
D 22-40 P256.Assembly.one_le_lam
D 42-50 P256.Assembly.rpow_large
D 52-79 P256.Assembly.decay
D 81-108 P256.Assembly.sq_le_of_cos_ge
D 110-127 P256.Assembly.kappa_bound
D 129-138 P256.Assembly.Tpow_le
D 140-221 P256.Assembly.cap_card
```

### `P256/Bernstein/Direct.lean`

```text
D 23-24 P256.Bernstein.tag
D 26-31 P256.Bernstein.unit_bounds
D 33-40 P256.Bernstein.far_normal
D 42-53 P256.Bernstein.different_signs
D 55-63 P256.Bernstein.cut
D 65-71 P256.Bernstein.mixed_gap
D 73-114 P256.Bernstein.separated
D 116-129 P256.Bernstein.far_tag
D 131-145 P256.Bernstein.near_tag
D 147-150 P256.Bernstein.mask_support
D 152-155 P256.Bernstein.mask_mul
D 157-221 P256.Bernstein.direct_gaussian_I
```

### `P256/Bernstein/Gaussian.lean`

```text
D 24-24 P256.Bernstein.Space
D 26-27 P256.Bernstein.gaussian
D 29-31 P256.Bernstein.waves
D 33-33 P256.Bernstein.window
D 35-35 P256.Bernstein.tone
D 37-37 P256.Bernstein.wave
D 39-39 P256.Bernstein.raised
D 41-45 P256.Bernstein.window_inv
D 47-53 P256.Bernstein.hasDeriv_tone
D 55-61 P256.Bernstein.hasDeriv_window
D 63-67 P256.Bernstein.hasDeriv_wave
D 69-77 P256.Bernstein.hasDeriv_raised
D 79-84 P256.Bernstein.norm_wave_sq
D 86-91 P256.Bernstein.wave_mem
D 93-106 P256.Bernstein.raised_mem
D 108-108 P256.Bernstein.U
D 110-110 P256.Bernstein.V
D 112-113 P256.Bernstein.Rep
D 115-116 P256.Bernstein.rep_u
D 118-119 P256.Bernstein.rep_v
D 125-127 P256.Bernstein.Rep.smul
D 129-131 P256.Bernstein.Rep.sub
D 133-135 P256.Bernstein.Rep.add
D 137-142 P256.Bernstein.Rep.sum
D 144-148 P256.Bernstein.Rep.integrable
D 150-155 P256.Bernstein.Rep.inner_eq
D 159-161 P256.Bernstein.conj_wave
D 163-183 P256.Bernstein.transfer
D 185-197 P256.Bernstein.wave_data
D 199-201 P256.Bernstein.l2
D 203-204 P256.Bernstein.Rep.mem
D 206-213 P256.Bernstein.Rep.norm_eq
D 215-221 P256.Bernstein.hasDerivAt_waves
D 223-226 P256.Bernstein.weighted_rep
D 228-231 P256.Bernstein.weighted_deriv_rep
D 233-243 P256.Bernstein.deriv_weighted_rep
D 245-272 P256.Bernstein.gaussian_bernstein
D 274-279 P256.Bernstein.f5
D 283-285 P256.Bernstein.Rep.integral_sq
D 287-325 P256.Bernstein.sobolev
D 327-348 P256.Bernstein.centered_norm
D 350-374 P256.Bernstein.wave_eval
D 376-393 P256.Bernstein.pointwise_sq
D 395-414 P256.Bernstein.pointwise
D 416-418 P256.Bernstein.wavesC
D 420-421 P256.Bernstein.wavesC_real
D 423-425 P256.Bernstein.shift
D 427-435 P256.Bernstein.wavesC_shift
D 437-445 P256.Bernstein.shift_deriv
D 447-485 P256.Bernstein.shift_l2
D 487-495 P256.Bernstein.pointwise_complex
```

### `P256/Bernstein/Groups.lean`

```text
D 21-54 P256.Bernstein.column_inner
D 56-58 P256.Bernstein.mask
D 60-63 P256.Bernstein.sum_mask
D 65-72 P256.Bernstein.energy
D 74-75 P256.Bernstein.pairTerm
D 77-92 P256.Bernstein.group_energy
D 94-105 P256.Bernstein.pair_bound
D 107-125 P256.Bernstein.gaussian_groups
D 127-150 P256.Bernstein.group_le_two
```

### `P256/Bernstein/Multiplier.lean`

```text
D 22-23 P256.Bernstein.atom
D 25-29 P256.Bernstein.atom_mem
D 31-34 P256.Bernstein.synth
D 36-47 P256.Bernstein.synth_ae
D 49-61 P256.Bernstein.norm_synth
D 63-78 P256.Bernstein.freq_bound
D 80-86 P256.Bernstein.freq_sq_bound
D 88-90 P256.Bernstein.iter
D 92-121 P256.Bernstein.iter_limit
D 123-144 P256.Bernstein.iter_bound
D 146-169 P256.Bernstein.sqrt_multiplier
D 171-181 P256.Bernstein.synth_congr
D 183-198 P256.Bernstein.norm_synth_translate
D 200-221 P256.Bernstein.window_bounds
D 223-249 P256.Bernstein.near_bound
D 251-284 P256.Bernstein.far_bound
D 286-288 P256.Bernstein.column
D 290-291 P256.Bernstein.column_ae
D 293-296 P256.Bernstein.synth_eq_sum
```

### `P256/Bernstein/Triangular.lean`

```text
D 21-55 P256.Bernstein.triangular_energy
D 57-59 P256.Bernstein.Frame P256.Bernstein.Frame.casesOn P256.Bernstein.Frame.mk P256.Bernstein.Frame.orth P256.Bernstein.Frame.rec P256.Bernstein.Frame.recOn P256.Bernstein.Frame.unit
D 61-65 P256.Bernstein.gs_frame
D 73-74 P256.Bernstein.Frame.length
D 76-88 P256.Bernstein.Frame.expand
D 90-115 P256.Bernstein.Frame.energy_aux
D 117-121 P256.Bernstein.Frame.parseval
D 123-124 P256.Bernstein.Frame.bessel
D 128-133 P256.Bernstein.WaveData P256.Bernstein.WaveData.adj P256.Bernstein.WaveData.casesOn P256.Bernstein.WaveData.gram P256.Bernstein.WaveData.mk P256.Bernstein.WaveData.rec P256.Bernstein.WaveData.recOn
D 143-153 P256.Bernstein.WaveData.norm_adjoint
D 155-176 P256.Bernstein.WaveData.operator
D 178-191 P256.Bernstein.WaveData.adjoint
D 195-214 P256.Bernstein.gs_triangular
D 222-267 P256.Bernstein.WaveData.off_diagonal
D 273-293 P256.Bernstein.Frame.diagonal
D 295-303 P256.Bernstein.Frame.remainder
D 307-333 P256.Bernstein.WaveData.bernstein
D 335-357 P256.Bernstein.WaveData.skew
D 359-422 P256.Bernstein.WaveData.evaluation
```

### `P256/Challenge.lean`

```text
D 25-26 P256.E2
D 28-33 P256.freqs
D 35-38 P256.IsEigenCoeff
D 40-46 P256.eigenfn
D 48-49 P256.nodalSet
D 51-61 P256.IsRegularArc
D 63-68 P256.stripWidths
D 70-72 P256.width
D 74-82 P256.Conjecture1
D 84-94 P256.CGBound
```

### `P256/ClaimI/CauchyData.lean`

```text
D 61-61 P256.ClaimI.CauchyData.l2_nonneg
D 63-64 P256.ClaimI.CauchyData.l2_sq
D 66-78 P256.ClaimI.CauchyData.l2_eq_norm_toLp
D 87-92 P256.ClaimI.CauchyData.l2_const_mul
D 94-96 P256.ClaimI.CauchyData.l2_neg
D 98-108 P256.ClaimI.CauchyData.l2_add_le
D 117-134 P256.ClaimI.CauchyData.l2_sum_le
D 136-138 P256.ClaimI.CauchyData.integrable_sq_norm_of_memLp
D 140-144 P256.ClaimI.CauchyData.l2_mono_norm
D 146-153 P256.ClaimI.CauchyData.l2_indicator_add_compl_le
D 155-156 P256.ClaimI.CauchyData.l2Set
D 158-158 P256.ClaimI.CauchyData.l2Set_nonneg
D 160-161 P256.ClaimI.CauchyData.l2Set_sq
D 163-170 P256.ClaimI.CauchyData.l2Set_eq_l2_indicator
D 172-176 P256.ClaimI.CauchyData.l2Set_mono_set
D 180-181 P256.ClaimI.CauchyData.norm_gaussian
D 192-195 P256.ClaimI.CauchyData.norm_gaussian_sq
D 224-226 P256.ClaimI.CauchyData.continuous_gaussian
D 228-233 P256.ClaimI.CauchyData.integrable_exp_neg_div_sq
D 259-262 P256.ClaimI.CauchyData.memLp_gaussian
D 264-268 P256.ClaimI.CauchyData.continuous_waves
D 270-278 P256.ClaimI.CauchyData.norm_waves_le
D 280-285 P256.ClaimI.CauchyData.memLp_waves_gaussian
D 305-306 P256.ClaimI.CauchyData.helmA
D 308-309 P256.ClaimI.CauchyData.bernB
D 311-314 P256.ClaimI.CauchyData.one_le_bernB
D 316-317 P256.ClaimI.CauchyData.bernB_pos
D 319-325 P256.ClaimI.CauchyData.deriv_waves
D 327-333 P256.ClaimI.CauchyData.deriv_deriv_waves
D 335-340 P256.ClaimI.CauchyData.helmA_waves
D 342-351 P256.ClaimI.CauchyData.iter_helmA_waves
D 353-358 P256.ClaimI.CauchyData.l2_deriv_le
D 360-372 P256.ClaimI.CauchyData.l2_deriv2_le
D 374-395 P256.ClaimI.CauchyData.l2_helmA_le
D 397-415 P256.ClaimI.CauchyData.l2_iter_helmA_le
D 417-426 P256.ClaimI.CauchyData.l2_iter_helmA_le_three_pow
D 430-432 P256.ClaimI.CauchyData.circleWave
D 438-441 P256.ClaimI.CauchyData.cauchyData
D 489-493 P256.ClaimI.CauchyData.abs_le_one_of_sq_add_sq_eq_one
D 495-506 P256.ClaimI.CauchyData.norm_cauchyData_le
D 521-529 P256.ClaimI.CauchyData.packet_eq_circleWave
D 531-549 P256.ClaimI.CauchyData.cauchyData_even
D 551-571 P256.ClaimI.CauchyData.cauchyData_odd
D 573-585 P256.ClaimI.CauchyData.l2_cauchyData_even_le
D 587-599 P256.ClaimI.CauchyData.l2_cauchyData_odd_le
D 603-611 P256.ClaimI.CauchyData.integral_exp_neg_div_two_sq
D 613-680 P256.ClaimI.CauchyData.l2Set_tail_le_of_bound
D 682-688 P256.ClaimI.CauchyData.l2Set_cauchyData_tail_le
D 690-703 P256.ClaimI.CauchyData.l2Set_cauchyData_tail_half_R
D 705-722 P256.ClaimI.CauchyData.two_pow_le_two_mul_factorial
D 724-727 P256.ClaimI.CauchyData.two_pow_le_two_mul_add_one_factorial
D 729-737 P256.ClaimI.CauchyData.sum_geom_range_le
D 739-766 P256.ClaimI.CauchyData.sum_geom_Ico_le
D 768-818 P256.ClaimI.CauchyData.circleWave_sub_taylor_norm_le
D 852-881 P256.ClaimI.CauchyData.sum_Ico_even_odd_le
D 883-895 P256.ClaimI.CauchyData.aestronglyMeasurable_finset_sum
D 897-909 P256.ClaimI.CauchyData.aestronglyMeasurable_circleWave_comp
D 925-964 P256.ClaimI.CauchyData.taylor_term_memLp_and_l2
D 966-1147 P256.ClaimI.CauchyData.cauchy_f0_indicator_le
D 1149-1164 P256.ClaimI.CauchyData.cauchy_f0_raw
D 1204-1232 P256.ClaimI.CauchyData.cauchy_B0_le_four_mul_u_B1
```

### `P256/ClaimI/CrossingDiscs.lean`

```text
D 62-63 P256.ClaimI.CrossingDiscs.cosZero
D 65-80 P256.ClaimI.CrossingDiscs.norm_cos_sq_eq
D 82-89 P256.ClaimI.CrossingDiscs.abs_cos_re_le_norm_cos
D 91-98 P256.ClaimI.CrossingDiscs.abs_sinh_im_le_norm_cos
D 100-119 P256.ClaimI.CrossingDiscs.norm_cos_le_exp_abs_im
D 121-132 P256.ClaimI.CrossingDiscs.abs_cos_add_int_mul_pi
D 134-145 P256.ClaimI.CrossingDiscs.abs_sin_add_int_mul_pi
D 147-160 P256.ClaimI.CrossingDiscs.cos_add_int_mul_pi_eq_pow
D 162-165 P256.ClaimI.CrossingDiscs.abs_sinh_eq_sinh_abs
D 167-182 P256.ClaimI.CrossingDiscs.id_le_sinh_of_nonneg
D 184-286 P256.ClaimI.CrossingDiscs.norm_cos_ge_outside_discs
D 288-373 P256.ClaimI.CrossingDiscs.norm_sub_sub_deriv_mul_le_of_circleIntegral
D 375-405 P256.ClaimI.CrossingDiscs.norm_cos_add_sub_sub_le
D 411-489 P256.ClaimI.CrossingDiscs.continuousOn_deriv_fst_of_separately_holomorphic
D 491-584 P256.ClaimI.CrossingDiscs.continuousOn_deriv_snd_of_separately_holomorphic
D 586-690 P256.ClaimI.CrossingDiscs.hasFDerivAt_uncurry_of_separately_holomorphic
D 692-709 P256.ClaimI.CrossingDiscs.deriv_im_eq_zero_of_real
D 715-718 P256.ClaimI.CrossingDiscs.outerDomain
D 720-772 P256.ClaimI.CrossingDiscs.isOpen_outerDomain
D 774-864 P256.ClaimI.CrossingDiscs.outer_branch
D 870-1077 P256.ClaimI.CrossingDiscs.exists_crossing_zero
D 1083-1298 P256.ClaimI.CrossingDiscs.local_crossing_rouche_bound
D 1300-1580 P256.ClaimI.CrossingDiscs.exists_local_crossing_branch
D 1586-1750 P256.ClaimI.CrossingDiscs.crossing_discs_continuation_half
D 1752-1776 P256.ClaimI.CrossingDiscs.crossing_discs_continuation
D 1778-1800 P256.ClaimI.CrossingDiscs.crossing_discs_continuation_of_uncurry
```

### `P256/ClaimI/DivisorBound.lean`

```text
D 31-144 P256.ClaimI.DivisorBound.divisors_card_le_const_mul_rpow
D 150-151 P256.ClaimI.DivisorBound.submultisets
D 153-155 P256.ClaimI.DivisorBound.mem_submultisets
D 157-162 P256.ClaimI.DivisorBound.card_submultisets_zero
D 164-189 P256.ClaimI.DivisorBound.card_submultisets_add
D 191-198 P256.ClaimI.DivisorBound.card_submultisets_sum
D 200-222 P256.ClaimI.DivisorBound.card_submultisets_nsmul_singleton
D 224-249 P256.ClaimI.DivisorBound.card_submultisets_nsmul_of_card_le_two
D 255-256 P256.ClaimI.DivisorBound.gaussianUnits
D 258-262 P256.ClaimI.DivisorBound.card_gaussianUnits_le_four
D 264-283 P256.ClaimI.DivisorBound.mem_gaussianUnits_of_isUnit
D 285-294 P256.ClaimI.DivisorBound.card_associated_filter_le_four
D 296-302 P256.ClaimI.DivisorBound.natAbs_norm_multiset_prod
D 304-311 P256.ClaimI.DivisorBound.pow_card_le_multiset_prod
D 313-351 P256.ClaimI.DivisorBound.card_factors'_natPrime_le_two
D 353-359 P256.ClaimI.DivisorBound.factors'_one
D 361-369 P256.ClaimI.DivisorBound.factors'_mul
D 371-376 P256.ClaimI.DivisorBound.factors'_pow
D 378-388 P256.ClaimI.DivisorBound.factors'_prod
D 390-405 P256.ClaimI.DivisorBound.factors'_nat_eq_sum
D 409-500 P256.ClaimI.DivisorBound.freqs_card_le_four_mul_divisors_sq
D 504-540 P256.ClaimI.DivisorBound.freqs_card_le_const_mul_rpow
D 542-565 P256.ClaimI.DivisorBound.freqs_card_le_rpow_eventually
```

### `P256/ClaimI/Final.lean`

```text
D 38-63 P256.ClaimI.DirectGaussianI
D 67-70 P256.ClaimI.cauchyData_zero_eq_waves
D 72-75 P256.ClaimI.cauchyData_one_eq_waves
D 77-97 P256.ClaimI.cauchyData_two_mul_add_three
D 99-115 P256.ClaimI.l2_cauchyData_two_mul_add_three_le
D 117-124 P256.ClaimI.packetYDerivAtZero_eq_cauchyData
D 126-133 P256.ClaimI.packetYDerivAtZero_const_mul
D 135-142 P256.ClaimI.packet_const_mul
D 144-150 P256.ClaimI.compl_Icc_subset_abs_ge
D 152-163 P256.ClaimI.integral_Icc_ge_of_tail
D 167-516 P256.ClaimI.claimI_of_direct_I
D 518-521 P256.ClaimI.claimI
```

### `P256/ClaimI/GraphFrame.lean`

```text
D 53-55 P256.ClaimI.GraphFrame.Xcoord
D 57-59 P256.ClaimI.GraphFrame.Ycoord
D 61-63 P256.ClaimI.GraphFrame.frame_eq_Xcoord_Ycoord
D 89-91 P256.ClaimI.GraphFrame.contDiff_coord
D 93-97 P256.ClaimI.GraphFrame.contDiff_Xcoord
D 99-103 P256.ClaimI.GraphFrame.contDiff_Ycoord
D 105-111 P256.ClaimI.GraphFrame.hasDerivAt_Xcoord
D 113-120 P256.ClaimI.GraphFrame.hasDerivAt_Ycoord
D 122-125 P256.ClaimI.GraphFrame.deriv_Xcoord_eq
D 127-130 P256.ClaimI.GraphFrame.deriv_Ycoord_eq
D 132-134 P256.ClaimI.GraphFrame.Xcoord_s₀
D 136-138 P256.ClaimI.GraphFrame.Ycoord_s₀
D 157-167 P256.ClaimI.GraphFrame.norm_deriv_sub_le
D 169-187 P256.ClaimI.GraphFrame.deriv_Xcoord_eq_sub_sq
D 189-211 P256.ClaimI.GraphFrame.deriv_Xcoord_bounds
D 213-223 P256.ClaimI.GraphFrame.strictMonoOn_Xcoord
D 225-263 P256.ClaimI.GraphFrame.Xcoord_slope_lower
D 265-273 P256.ClaimI.GraphFrame.abs_sub_le_abs_Xcoord
D 275-322 P256.ClaimI.GraphFrame.Xcoord_endpoints_lt
D 338-370 P256.ClaimI.GraphFrame.abs_deriv_Ycoord_le
D 372-668 P256.ClaimI.GraphFrame.tangent_frame_graph_on_eighth
D 724-929 P256.ClaimI.GraphFrame.extend_contDiff2_Icc_of_open
D 931-938 P256.ClaimI.GraphFrame.extend_contDiff2_Icc
D 944-949 P256.ClaimI.GraphFrame.neg_mem_freqs
D 951-956 P256.ClaimI.GraphFrame.omX_neg
D 958-963 P256.ClaimI.GraphFrame.omY_neg
D 965-978 P256.ClaimI.GraphFrame.frame_phase_identity
D 980-995 P256.ClaimI.GraphFrame.packet_frame_eq_sum_eigen
D 997-1024 P256.ClaimI.GraphFrame.packet_real_on_real_of_symm
D 1026-1033 P256.ClaimI.GraphFrame.packet_real_on_real
D 1035-1047 P256.ClaimI.GraphFrame.packet_real_on_real_filter
D 1049-1064 P256.ClaimI.GraphFrame.packet_frame_eq_eigenfn_freqs
D 1066-1089 P256.ClaimI.GraphFrame.packet_frame_eq_eigenfn_of_support
D 1091-1100 P256.ClaimI.GraphFrame.packet_eq_zero_of_nodal
D 1112-1118 P256.ClaimI.GraphFrame.frame_translate_X
D 1151-1168 P256.ClaimI.GraphFrame.packet_normalize_pos_mul
D 1170-1219 P256.ClaimI.GraphFrame.shifted_graph_parametrization
```

### `P256/ClaimI/ProductComparison.lean`

```text
D 224-258 P256.ClaimI.ProductComparison.exists_basepoint_half
D 260-283 P256.ClaimI.ProductComparison.exists_basepoint_half_rpow
D 285-316 P256.ClaimI.ProductComparison.gaussian_ratio_bound_of_mul_le
D 329-348 P256.ClaimI.ProductComparison.gaussian_ratio_le_two
D 350-354 P256.ClaimI.ProductComparison.norm_bernstein_gaussian
D 356-362 P256.ClaimI.ProductComparison.norm_bernstein_gaussian_ratio_bound
D 366-390 P256.ClaimI.ProductComparison.exists_phase_eq_cos_sin
D 392-412 P256.ClaimI.ProductComparison.norm_sin_le_exp_abs_im
D 414-416 P256.ClaimI.ProductComparison.differentiable_deriv_entire
D 418-422 P256.ClaimI.ProductComparison.hasDerivAt_comp_real
D 424-486 P256.ClaimI.ProductComparison.volterra_identity
D 488-556 P256.ClaimI.ProductComparison.volterra_approx
D 558-572 P256.ClaimI.ProductComparison.volterra_cos_approx
D 574-587 P256.ClaimI.ProductComparison.volterra_cos_approx_of_real_init
D 591-594 P256.ClaimI.ProductComparison.packetYDerivAtZero
D 599-600 P256.ClaimI.ProductComparison.negHelmholtzOp
D 608-612 P256.ClaimI.ProductComparison.packetYDerivAtZero_one
D 614-627 P256.ClaimI.ProductComparison.hasDerivAt_expSum_omX
D 629-632 P256.ClaimI.ProductComparison.differentiable_packetYDerivAtZero
D 634-678 P256.ClaimI.ProductComparison.neg_helmholtzOp_packetYDerivAtZero
D 680-691 P256.ClaimI.ProductComparison.helmholtz_cauchy_even
D 693-704 P256.ClaimI.ProductComparison.helmholtz_cauchy_odd
D 706-716 P256.ClaimI.ProductComparison.sum_range_two_mul_eq_even_add_odd
D 718-740 P256.ClaimI.ProductComparison.tsum_eq_even_add_odd
D 742-771 P256.ClaimI.ProductComparison.hasSum_packet_y
D 773-778 P256.ClaimI.ProductComparison.packet_eq_tsum_y
D 780-796 P256.ClaimI.ProductComparison.summable_norm_packet_y_term
D 798-826 P256.ClaimI.ProductComparison.packet_sub_y_cos_eq
D 859-876 P256.ClaimI.ProductComparison.exp_two_sqrt_three_le
D 878-911 P256.ClaimI.ProductComparison.tsum_even_two_sqrt_three_le
D 913-950 P256.ClaimI.ProductComparison.tsum_odd_tail_two_sqrt_three_le
D 952-1102 P256.ClaimI.ProductComparison.product_approx_of_cauchy_bounds
D 1104-1186 P256.ClaimI.ProductComparison.product_approx_of_helmholtz_bounds
D 1188-1207 P256.ClaimI.ProductComparison.packet_shift_scale
D 1242-1244 P256.ClaimI.ProductComparison.differentiable_packet_y
D 1260-1269 P256.ClaimI.ProductComparison.finset_expSum_eq_wavesC
D 1287-1304 P256.ClaimI.ProductComparison.finset_expSum_pointwise_complex
D 1317-1330 P256.ClaimI.ProductComparison.packetYDerivAtZero_pointwise_complex
D 1332-1352 P256.ClaimI.ProductComparison.packetYDerivAtZero_shift_scale
D 1354-1414 P256.ClaimI.ProductComparison.packetYDerivAtZero_shifted_norm_le
D 1638-1845 P256.ClaimI.ProductComparison.product_approx_of_direct_gaussian
D 1849-1863 P256.ClaimI.ProductComparison.differentiable_uncurry_packet
D 1865-1889 P256.ClaimI.ProductComparison.product_approx_to_downstream_inputs
D 1891-1917 P256.ClaimI.ProductComparison.crossing_discs_of_product_approx
```

### `P256/ClaimI/Rouche.lean`

```text
D 47-71 P256.ClaimI.Rouche.exists_ball_subset_of_closedBall_subset_open
D 73-95 P256.ClaimI.Rouche.exists_ball_no_extra_zeros
D 97-100 P256.ClaimI.Rouche.add_ofReal_mem_sphere
D 102-116 P256.ClaimI.Rouche.analyticOrderAt_ne_top_of_sphere_ne_zero
D 118-125 P256.ClaimI.Rouche.divisor_eq_analyticOrderNatAt
D 127-147 P256.ClaimI.Rouche.zeroSet_finite
D 149-242 P256.ClaimI.Rouche.zero_factorization_ball
D 248-347 P256.ClaimI.Rouche.weighted_argument_principle_ball
D 349-358 P256.ClaimI.Rouche.argument_principle_ball
D 360-362 P256.ClaimI.Rouche.zeroCount
D 364-384 P256.ClaimI.Rouche.zeroCount_eq_sum
D 390-396 P256.ClaimI.Rouche.sphere_ne_zero_left_of_rouche
D 398-408 P256.ClaimI.Rouche.sphere_ne_zero_homotopy_of_rouche
D 410-414 P256.ClaimI.Rouche.sphere_ne_zero_add_of_rouche
D 416-446 P256.ClaimI.Rouche.nat_valued_continuousOn_Icc_eq
D 448-570 P256.ClaimI.Rouche.rouche_ball
D 572-580 P256.ClaimI.Rouche.rouche_ball_zeroCount
D 586-649 P256.ClaimI.Rouche.existsUnique_simple_root_of_sum_order_eq_one
D 651-660 P256.ClaimI.Rouche.existsUnique_simple_root_of_zeroCount_eq_one
D 662-687 P256.ClaimI.Rouche.zeroCount_linear_eq_one
D 689-708 P256.ClaimI.Rouche.existsUnique_simple_root_of_rouche_linear
D 714-1111 P256.ClaimI.Rouche.differentiableOn_weighted_logDeriv_circleIntegral
D 1113-1143 P256.ClaimI.Rouche.differentiableOn_unique_simple_root
D 1162-1202 P256.ClaimI.Rouche.differentiableOn_unique_simple_root_of_rouche_linear
D 1208-1215 P256.ClaimI.Rouche.differentiableOn_removable_of_tendsto
D 1217-1233 P256.ClaimI.Rouche.differentiableOn_removable_of_bound
```

### `P256/ClaimI/SpectralCut.lean`

```text
D 58-60 P256.ClaimI.SpectralCut.omComplex
D 62-64 P256.ClaimI.SpectralCut.omComplex_re
D 66-68 P256.ClaimI.SpectralCut.omComplex_im
D 70-80 P256.ClaimI.SpectralCut.omX_sq_add_omY_sq
D 82-86 P256.ClaimI.SpectralCut.abs_omX_le_one
D 88-91 P256.ClaimI.SpectralCut.abs_omY_le_one
D 93-100 P256.ClaimI.SpectralCut.norm_omComplex_eq_one
D 102-121 P256.ClaimI.SpectralCut.omComplex_sep
D 125-148 P256.ClaimI.SpectralCut.iteratedDeriv_expSum
D 150-190 P256.ClaimI.SpectralCut.moment_bound_of_unit_bidisc_bound
D 192-222 P256.ClaimI.SpectralCut.coeff_l1_bound_explicit
D 224-229 P256.ClaimI.SpectralCut.factorial_le_pow_of_le
D 231-288 P256.ClaimI.SpectralCut.coeff_l1_bound_exp
D 290-312 P256.ClaimI.SpectralCut.norm_cos_sub_ofReal_le
D 314-373 P256.ClaimI.SpectralCut.coeff_l1_bound_of_product_approx
D 377-380 P256.ClaimI.SpectralCut.packetDerivY
D 382-399 P256.ClaimI.SpectralCut.hasDerivAt_packet_y
D 401-428 P256.ClaimI.SpectralCut.packetDerivY_approx_of_product_approx
D 430-443 P256.ClaimI.SpectralCut.exists_omX_gap
D 445-447 P256.ClaimI.SpectralCut.gaussDensity
D 449-451 P256.ClaimI.SpectralCut.gaussDensity_nonneg
D 453-454 P256.ClaimI.SpectralCut.gaussDensity_neg
D 456-461 P256.ClaimI.SpectralCut.integrable_gaussDensity
D 463-506 P256.ClaimI.SpectralCut.integral_cexp_mul_gaussDensity
D 508-521 P256.ClaimI.SpectralCut.integral_gaussDensity_eq_one
D 523-587 P256.ClaimI.SpectralCut.integral_gaussDensity_Ioi_le
D 589-616 P256.ClaimI.SpectralCut.integral_gaussDensity_compl_Icc_le
D 618-635 P256.ClaimI.SpectralCut.integral_gaussDensity_compl_Icc_le_exp
D 637-645 P256.ClaimI.SpectralCut.integrable_mul_gaussDensity
D 647-950 P256.ClaimI.SpectralCut.cap_mass_lower_bound_raw
D 952-970 P256.ClaimI.SpectralCut.cap_mass_lower_bound
D 972-977 P256.ClaimI.SpectralCut.nonempty_of_sum_norm_pos
D 981-983 P256.ClaimI.SpectralCut.cutPacket
D 985-992 P256.ClaimI.SpectralCut.differentiableOn_cutPacket
D 994-1103 P256.ClaimI.SpectralCut.cutPacket_norm_le
D 1105-1133 P256.ClaimI.SpectralCut.zeroSet_ball_finite_of_center_ne_zero
D 1135-1209 P256.ClaimI.SpectralCut.cutPacket_submean_bound
D 1211-1276 P256.ClaimI.SpectralCut.normalized_cap_packet_bound
D 1302-1374 P256.ClaimI.SpectralCut.spectralCut_of_product_approx
D 1376-1447 P256.ClaimI.SpectralCut.submean_threshold_of_card_le_rpow
D 1449-1602 P256.ClaimI.SpectralCut.spectralCut_eventually
```

### `P256/ClaimII/Certificate.lean`

```text
D 25-28 P256.ClaimII.Family.along
D 30-32 P256.ClaimII.Family.small_along
D 37-57 P256.ClaimII.Family.equations_small
D 60-82 P256.ClaimII.Family.K_along
D 85-100 P256.ClaimII.Family.K_path
D 104-106 P256.ClaimII.claimII_of_exact
```

### `P256/ClaimII/Chord.lean`

```text
D 23-23 P256.ClaimII.Chord.Weight
D 27-28 P256.ClaimII.Chord.key
D 30-32 P256.ClaimII.Chord.key_add
D 34-41 P256.ClaimII.Chord.key_inj
D 43-64 P256.ClaimII.Chord.min_product
D 66-75 P256.ClaimII.Chord.lower
D 77-81 P256.ClaimII.Chord.LowerChord
D 83-104 P256.ClaimII.Chord.inherited
D 106-131 P256.ClaimII.Chord.two_chords
```

### `P256/ClaimII/CommonFactor.lean`

```text
D 22-22 P256.ClaimII.Plane
D 23-23 P256.ClaimII.Exponent
D 29-39 P256.ClaimII.Tangent.stable_span
D 43-60 P256.ClaimII.Tangent.no_power
D 62-84 P256.ClaimII.Tangent.prime_below
D 87-99 P256.ClaimII.Tangent.principal_below
D 101-114 P256.ClaimII.Tangent.common_factor
```

### `P256/ClaimII/Curvature.lean`

```text
D 24-24 P256.ClaimII.Data.X
D 25-25 P256.ClaimII.Data.XX
D 26-26 P256.ClaimII.Data.XY
D 27-27 P256.ClaimII.Data.YY
D 29-32 P256.ClaimII.Data.K
D 34-35 P256.ClaimII.Data.err
D 37-39 P256.ClaimII.Data.X_controlled
D 41-54 P256.ClaimII.Data.err_controlled
D 56-64 P256.ClaimII.Data.first_deriv
D 66-72 P256.ClaimII.Data.deriv_X
D 74-80 P256.ClaimII.Data.deriv_Y
D 82-93 P256.ClaimII.Data.second_deriv
D 95-104 P256.ClaimII.Data.curvature_identity
D 106-111 P256.ClaimII.Data.curv_ge
D 119-139 P256.ClaimII.Family.normal_flat
D 141-144 P256.ClaimII.Family.obstruction
```

### `P256/ClaimII/Differential.lean`

```text
D 26-31 P256.ClaimII.Expr.Deg P256.ClaimII.Expr.Deg.add P256.ClaimII.Expr.Deg.atom P256.ClaimII.Expr.Deg.casesOn P256.ClaimII.Expr.Deg.mul P256.ClaimII.Expr.Deg.rec P256.ClaimII.Expr.Deg.recOn P256.ClaimII.Expr.Deg.sub
D 33-38 P256.ClaimII.Expr.Deg.differentiate
D 40-45 P256.ClaimII.Expr.test_degree
D 47-61 P256.ClaimII.Expr.Deg.deriv
D 63-70 P256.ClaimII.Expr.eval_at_one
D 74-82 P256.ClaimII.Shifted P256.ClaimII.Shifted.M P256.ClaimII.Shifted.casesOn P256.ClaimII.Shifted.dx P256.ClaimII.Shifted.dy P256.ClaimII.Shifted.hx P256.ClaimII.Shifted.hy P256.ClaimII.Shifted.mk P256.ClaimII.Shifted.mk.noConfusion P256.ClaimII.Shifted.noConfusion P256.ClaimII.Shifted.rec P256.ClaimII.Shifted.recOn P256.ClaimII.Shifted.x P256.ClaimII.Shifted.y
D 88-88 P256.ClaimII.Shifted.tangent
D 90-90 P256.ClaimII.Shifted.shift
D 92-93 P256.ClaimII.Shifted.tangent_apply
D 95-100 P256.ClaimII.Shifted.tangent_atom
D 102-109 P256.ClaimII.Shifted.tangent_test
D 111-112 P256.ClaimII.Shifted.generators
D 114-115 P256.ClaimII.Shifted.test_mem
D 117-118 P256.ClaimII.Shifted.positive_mem
D 120-128 P256.ClaimII.Shifted.stable
D 132-140 P256.ClaimII.Shifted.vanishes
D 142-150 P256.ClaimII.Shifted.positive_ne_zero
D 152-168 P256.ClaimII.Shifted.simple_zero
D 170-175 P256.ClaimII.Shifted.factor
```

### `P256/ClaimII/Equations.lean`

```text
D 25-25 P256.ClaimII.Algebraic.Param
D 26-26 P256.ClaimII.Algebraic.Var
D 28-33 P256.ClaimII.Algebraic.Admissible
D 37-38 P256.ClaimII.Algebraic.det
D 40-41 P256.ClaimII.Algebraic.Xdir
D 43-44 P256.ClaimII.Algebraic.Ydir
D 46-47 P256.ClaimII.Algebraic.coeff
D 49-49 P256.ClaimII.Algebraic.pairing
D 51-54 P256.ClaimII.Algebraic.moments
D 56-58 P256.ClaimII.Algebraic.curvature
D 60-64 P256.ClaimII.Algebraic.Index P256.ClaimII.Algebraic.Index.casesOn P256.ClaimII.Algebraic.Index.ctorElim P256.ClaimII.Algebraic.Index.noConfusion P256.ClaimII.Algebraic.Index.pair P256.ClaimII.Algebraic.Index.pair.elim P256.ClaimII.Algebraic.Index.rec P256.ClaimII.Algebraic.Index.recOn P256.ClaimII.Algebraic.Index.start P256.ClaimII.Algebraic.Index.start.elim P256.ClaimII.Algebraic.Index.test P256.ClaimII.Algebraic.Index.test.elim P256.ClaimII.Algebraic.Index.test.noConfusion
D 66-69 P256.ClaimII.Algebraic.equation
D 71-72 P256.ClaimII.Algebraic.target
D 74-79 P256.ClaimII.Algebraic.ExactObstruction
D 81-84 P256.ClaimII.Algebraic.map_moments
D 86-92 P256.ClaimII.Algebraic.map_eval
D 94-99 P256.ClaimII.Algebraic.map_equation
D 101-104 P256.ClaimII.Algebraic.map_target
D 106-106 P256.ClaimII.Algebraic.RingOf
D 108-108 P256.ClaimII.Algebraic.par
D 109-109 P256.ClaimII.Algebraic.vars
D 111-142 P256.ClaimII.Algebraic.target_small
```

### `P256/ClaimII/Euler.lean`

```text
D 25-25 P256.ClaimII.Operator
D 27-29 P256.ClaimII.euler
D 31-33 P256.ClaimII.euler_apply
D 35-39 P256.ClaimII.euler_monomial
D 41-46 P256.ClaimII.euler_eigen
D 48-52 P256.ClaimII.stable_factor
D 54-60 P256.ClaimII.euler_combine
D 62-84 P256.ClaimII.invariant_direction
D 86-94 P256.ClaimII.curvature_of_direction
D 96-115 P256.ClaimII.shift_stable
D 117-140 P256.ClaimII.line_curvature
```

### `P256/ClaimII/Evaluation.lean`

```text
D 26-27 P256.ClaimII.Data.parameters
D 29-34 P256.ClaimII.Data.values
D 36-50 P256.ClaimII.Data.admissible
D 52-58 P256.ClaimII.Data.parameters_bound
D 60-66 P256.ClaimII.Data.term_false
D 68-71 P256.ClaimII.Data.phase_bound
D 73-77 P256.ClaimII.Data.phase_pair
D 79-92 P256.ClaimII.Data.values_bound
D 94-103 P256.ClaimII.Data.det_values
D 105-108 P256.ClaimII.Data.Xdir_eval
D 110-113 P256.ClaimII.Data.Ydir_eval
D 115-117 P256.ClaimII.Data.enum_sum
D 119-122 P256.ClaimII.Data.pairing_values
D 124-131 P256.ClaimII.Data.moments_eval
D 133-134 P256.ClaimII.Data.curvature_table
D 136-139 P256.ClaimII.Data.target_eval
```

### `P256/ClaimII/Final.lean`

```text
D 24-47 P256.ClaimII.Algebraic.exact_field
D 49-60 P256.ClaimII.Algebraic.exact_obstruction
D 64-66 P256.ClaimII.claimII
```

### `P256/ClaimII/Iterates.lean`

```text
D 22-28 P256.ClaimII.Expr P256.ClaimII.Expr.add P256.ClaimII.Expr.add.elim P256.ClaimII.Expr.add.noConfusion P256.ClaimII.Expr.atom P256.ClaimII.Expr.atom.elim P256.ClaimII.Expr.atom.noConfusion P256.ClaimII.Expr.below P256.ClaimII.Expr.brecOn P256.ClaimII.Expr.casesOn P256.ClaimII.Expr.ctorElim P256.ClaimII.Expr.mul P256.ClaimII.Expr.mul.elim P256.ClaimII.Expr.mul.noConfusion P256.ClaimII.Expr.noConfusion P256.ClaimII.Expr.rec P256.ClaimII.Expr.recOn P256.ClaimII.Expr.sub P256.ClaimII.Expr.sub.elim P256.ClaimII.Expr.sub.noConfusion
D 34-39 P256.ClaimII.Expr.eval
D 41-46 P256.ClaimII.Expr.diff
D 48-48 P256.ClaimII.Expr.F
D 49-49 P256.ClaimII.Expr.G
D 51-51 P256.ClaimII.Expr.D
D 53-56 P256.ClaimII.Expr.test
D 60-62 P256.ClaimII.signed
D 68-68 P256.ClaimII.Data.amplitude
D 70-71 P256.ClaimII.Data.term
D 73-74 P256.ClaimII.Data.table
D 76-76 P256.ClaimII.Data.tr
D 78-79 P256.ClaimII.Data.tr_F
D 81-86 P256.ClaimII.Data.tr_G
D 88-89 P256.ClaimII.Data.tr_dF_X
D 91-92 P256.ClaimII.Data.tr_dF_Y
D 94-101 P256.ClaimII.Data.term_deriv
D 103-111 P256.ClaimII.Data.table_deriv
D 113-130 P256.ClaimII.Data.tr_deriv
D 132-141 P256.ClaimII.Data.tr_D
D 143-143 P256.ClaimII.Data.norm_signed
D 145-158 P256.ClaimII.Data.term_bound
D 160-177 P256.ClaimII.Data.table_controlled
D 179-184 P256.ClaimII.Data.tr_controlled
D 192-199 P256.ClaimII.Family.conjugate_flat
D 201-210 P256.ClaimII.Family.tangent_flat
D 212-217 P256.ClaimII.Family.tests_flat
```

### `P256/ClaimII/Packet.lean`

```text
D 23-23 P256.ClaimII.Point
D 25-41 P256.ClaimII.Data P256.ClaimII.Data.H P256.ClaimII.Data.J P256.ClaimII.Data.bound P256.ClaimII.Data.c P256.ClaimII.Data.cap P256.ClaimII.Data.casesOn P256.ClaimII.Data.curve P256.ClaimII.Data.hol P256.ClaimII.Data.lam P256.ClaimII.Data.large P256.ClaimII.Data.lattice P256.ClaimII.Data.mk P256.ClaimII.Data.mk.noConfusion P256.ClaimII.Data.noConfusion P256.ClaimII.Data.normalized P256.ClaimII.Data.real P256.ClaimII.Data.rec P256.ClaimII.Data.recOn P256.ClaimII.Data.sg P256.ClaimII.Data.sign P256.ClaimII.Data.φ
D 47-47 P256.ClaimII.Data.α
D 48-48 P256.ClaimII.Data.β
D 49-49 P256.ClaimII.Data.node
D 51-52 P256.ClaimII.Data.wave
D 54-56 P256.ClaimII.Data.mode
D 58-58 P256.ClaimII.Data.moment
D 60-60 P256.ClaimII.Data.pos
D 62-68 P256.ClaimII.Data.unit
D 70-71 P256.ClaimII.Data.abs_α
D 73-74 P256.ClaimII.Data.abs_β
D 76-78 P256.ClaimII.Data.norm_node
D 80-96 P256.ClaimII.Data.node_sep
D 98-100 P256.ClaimII.Data.moment_zero
D 102-103 P256.ClaimII.Data.norm_wave_real
D 105-106 P256.ClaimII.Data.hol_at
D 108-116 P256.ClaimII.Data.slope_bound
D 118-124 P256.ClaimII.Data.wave_deriv
D 126-129 P256.ClaimII.Data.mode_deriv
D 131-142 P256.ClaimII.Data.norm_wave_le
D 144-158 P256.ClaimII.Data.mode_controlled
D 160-163 P256.ClaimII.Data.moment_controlled
D 165-167 P256.ClaimII.Data.graph_controlled
```

### `P256/ClaimII/PlanePacket.lean`

```text
D 22-22 P256.ClaimII.Algebraic.Covers
D 24-29 P256.ClaimII.Algebraic.exists_cover
D 31-33 P256.ClaimII.Algebraic.lifted
D 35-39 P256.ClaimII.Algebraic.lifted_int
D 41-43 P256.ClaimII.Algebraic.lifted_cast
D 45-51 P256.ClaimII.Algebraic.lifted_inj
D 53-56 P256.ClaimII.Algebraic.atomPoly
D 58-60 P256.ClaimII.Algebraic.eval_atomPoly
D 62-67 P256.ClaimII.Algebraic.mem_atomPoly
D 69-76 P256.ClaimII.Algebraic.negative_ne_zero
D 78-90 P256.ClaimII.Algebraic.packet_line
D 92-102 P256.ClaimII.Algebraic.x_atomPoly
D 104-114 P256.ClaimII.Algebraic.y_atomPoly
```

### `P256/ClaimII/Recovery.lean`

```text
D 26-27 P256.ClaimII.Data.Y
D 29-31 P256.ClaimII.Data.Y_controlled
D 33-42 P256.ClaimII.Data.moment_one
D 44-49 P256.ClaimII.Data.node_mul
D 51-67 P256.ClaimII.Data.moment_step
D 69-72 P256.ClaimII.Data.slope_factor
D 76-80 P256.ClaimII.Family P256.ClaimII.Family.a P256.ClaimII.Family.card P256.ClaimII.Family.casesOn P256.ClaimII.Family.growth P256.ClaimII.Family.mk P256.ClaimII.Family.mk.noConfusion P256.ClaimII.Family.noConfusion P256.ClaimII.Family.rec P256.ClaimII.Family.recOn
D 86-89 P256.ClaimII.Family.scale
D 91-91 P256.ClaimII.Family.M
D 93-100 P256.ClaimII.Family.first
D 102-118 P256.ClaimII.Family.step
D 120-127 P256.ClaimII.Family.moments_flat
D 129-165 P256.ClaimII.Family.not_all_small
D 167-170 P256.ClaimII.Family.recover
```

### `P256/ClaimII/Reduction.lean`

```text
D 21-44 P256.ClaimII.bad_family
D 46-51 P256.ClaimII.claimII_of_curvature
```

### `P256/ClaimII/Semicircle.lean`

```text
D 21-24 P256.ClaimII.Chord.axis
D 26-56 P256.ClaimII.Chord.circle_chord
D 58-71 P256.ClaimII.Chord.separate
D 73-76 P256.ClaimII.Chord.Line
D 78-105 P256.ClaimII.Chord.integer_line
D 107-110 P256.ClaimII.Chord.Arc
D 112-120 P256.ClaimII.Chord.tilt
D 122-128 P256.ClaimII.Chord.arc_chord
D 130-136 P256.ClaimII.Chord.arc_chord_neg
D 138-177 P256.ClaimII.Chord.common_line
```

### `P256/ClaimII/Small.lean`

```text
D 21-25 P256.ClaimII.Scale P256.ClaimII.Scale.casesOn P256.ClaimII.Scale.lim P256.ClaimII.Scale.mk P256.ClaimII.Scale.mk.noConfusion P256.ClaimII.Scale.noConfusion P256.ClaimII.Scale.pos P256.ClaimII.Scale.rec P256.ClaimII.Scale.recOn P256.ClaimII.Scale.t
D 27-29 P256.ClaimII.Controlled
D 35-37 P256.ClaimII.Scale.Small
D 39-41 P256.ClaimII.Scale.Flat
D 43-45 P256.ClaimII.Scale.absorb
D 47-49 P256.ClaimII.Scale.Small.mono
D 51-52 P256.ClaimII.Scale.Small.congr
D 54-63 P256.ClaimII.Scale.Small.sub
D 65-75 P256.ClaimII.Scale.Small.mul_left
D 77-83 P256.ClaimII.Scale.Small.cancel
D 85-89 P256.ClaimII.Scale.Small.of_pow
D 91-92 P256.ClaimII.Scale.Flat.zero
D 94-95 P256.ClaimII.Scale.Flat.sub
D 101-115 P256.ClaimII.Controlled.deriv
D 117-122 P256.ClaimII.Controlled.along
D 124-128 P256.ClaimII.Scale.Flat.mul_left
D 130-157 P256.ClaimII.slope_estimate
D 159-190 P256.ClaimII.Scale.Flat.deriv
D 192-193 P256.ClaimII.Controlled.const
D 195-203 P256.ClaimII.Controlled.mul
D 205-213 P256.ClaimII.Controlled.sub
D 215-217 P256.ClaimII.Controlled.add
D 219-222 P256.ClaimII.Scale.Small.add
D 224-226 P256.ClaimII.Scale.Flat.add
D 228-230 P256.ClaimII.Scale.Flat.mul_right
```

### `P256/ClaimII/Specialization.lean`

```text
D 23-29 P256.ClaimII.Scale.moderate_eval
D 31-32 P256.ClaimII.Scale.SystemRing
D 34-35 P256.ClaimII.Scale.specialize
D 37-39 P256.ClaimII.Scale.specialize_C
D 41-43 P256.ClaimII.Scale.specialize_X
D 45-58 P256.ClaimII.Scale.moderate_specialize
D 60-61 P256.ClaimII.Scale.paramPrime
D 63-68 P256.ClaimII.Scale.prime_fiber
D 70-107 P256.ClaimII.Scale.integral_transfer
```

### `P256/ClaimII/Transfer.lean`

```text
D 27-29 P256.ClaimII.Scale.Moderate
D 31-36 P256.ClaimII.Scale.moderate_of_bound
D 38-45 P256.ClaimII.Scale.Moderate.mul
D 47-65 P256.ClaimII.Scale.Moderate.add
D 69-93 P256.ClaimII.Scale.smallIdeal
D 95-106 P256.ClaimII.Scale.smallIdeal_radical
D 110-113 P256.ClaimII.Scale.good
D 115-121 P256.ClaimII.Scale.good_constructible
D 123-160 P256.ClaimII.Scale.on_piece
D 162-183 P256.ClaimII.Scale.transfer
```

### `P256/GraphCurv.lean`

```text
D 27-31 P256.Assembly.frame
D 33-36 P256.Assembly.coord_deriv
D 38-40 P256.Assembly.norm_sq_E2
D 43-262 P256.Assembly.graph_curv
```

### `P256/Moments.lean`

```text
D 25-40 P256.Moments.step
D 42-64 P256.Moments.iterate
D 66-95 P256.Moments.coeff_bound
D 97-109 P256.Moments.coeff_bound_lattice
```

### `P256/Sanity.lean`

```text
D 24-48 P256.mem_freqs
D 65-84 P256.tangent_le
D 86-87 P256.rot
D 89-90 P256.norm_rot
D 92-94 P256.inner_rot
D 96-169 P256.width_mem
D 171-176 P256.stripWidths_nonneg
D 178-184 P256.width_bounds
```

### `P256/Scales/Errors.lean`

```text
D 21-30 P256.Scales.Errors P256.Scales.Errors.casesOn P256.Scales.Errors.hc P256.Scales.Errors.hc2 P256.Scales.Errors.hmass P256.Scales.Errors.hsmall P256.Scales.Errors.hsmall3 P256.Scales.Errors.hu P256.Scales.Errors.hu2 P256.Scales.Errors.hu4 P256.Scales.Errors.hu96 P256.Scales.Errors.mk P256.Scales.Errors.rec P256.Scales.Errors.recOn
D 34-59 P256.Scales.errors
D 61-100 P256.Scales.product_error
```

### `P256/Scales/Final.lean`

```text
D 24-37 P256.Scales.Bounds P256.Scales.Bounds.casesOn P256.Scales.Bounds.hT P256.Scales.Bounds.hcost P256.Scales.Bounds.hgraph P256.Scales.Bounds.hlam P256.Scales.Bounds.hm P256.Scales.Bounds.hmT P256.Scales.Bounds.hρ P256.Scales.Bounds.mk P256.Scales.Bounds.rec P256.Scales.Bounds.recOn P256.Scales.Bounds.toErrors P256.Scales.Bounds.toGeometry P256.Scales.Bounds.toWindow
D 39-57 P256.Scales.bounds_of_geometry
D 59-118 P256.Scales.bounds_eventually
```

### `P256/Scales/Geometry.lean`

```text
D 21-39 P256.Scales.Geometry P256.Scales.Geometry.casesOn P256.Scales.Geometry.hD P256.Scales.Geometry.hDeq P256.Scales.Geometry.hDle P256.Scales.Geometry.hL P256.Scales.Geometry.hR P256.Scales.Geometry.hRL P256.Scales.Geometry.hRT P256.Scales.Geometry.hReq P256.Scales.Geometry.hW P256.Scales.Geometry.hratio P256.Scales.Geometry.hturn P256.Scales.Geometry.hδ P256.Scales.Geometry.hδeq P256.Scales.Geometry.hκ P256.Scales.Geometry.hκR P256.Scales.Geometry.hσ P256.Scales.Geometry.hσlarge P256.Scales.Geometry.hσδ P256.Scales.Geometry.mk P256.Scales.Geometry.rec P256.Scales.Geometry.recOn
D 43-65 P256.Scales.cost_scale
D 67-116 P256.Scales.geometry
```

### `P256/Scales/Window.lean`

```text
D 20-29 P256.Scales.Window P256.Scales.Window.casesOn P256.Scales.Window.hbern P256.Scales.Window.hfar P256.Scales.Window.hgap P256.Scales.Window.hgauss P256.Scales.Window.hheight P256.Scales.Window.hmdiv P256.Scales.Window.hmσ P256.Scales.Window.hslope P256.Scales.Window.hwin P256.Scales.Window.mk P256.Scales.Window.rec P256.Scales.Window.recOn
D 33-39 P256.Scales.bernstein_three
D 41-54 P256.Scales.far_gap
D 56-103 P256.Scales.window
```

### `P256/Selection/Active.lean`

```text
D 25-40 P256.Selection.active_card_bounds
D 42-83 P256.Selection.exists_active_centre
```

### `P256/Selection/Centre.lean`

```text
D 24-25 P256.Selection.projection
D 27-32 P256.Selection.projection_deriv
D 34-67 P256.Selection.projection_sq
D 69-116 P256.Selection.projection_grid
D 118-167 P256.Selection.exists_grid_projection
D 169-181 P256.Selection.tangent_angle
D 183-248 P256.Selection.exists_projected_centre
```

### `P256/Selection/Coefficients.lean`

```text
D 23-43 P256.Selection.moment_l2
D 45-46 P256.Selection.coeffCost
D 48-83 P256.Selection.sum_norm_le
D 85-97 P256.Selection.l2_pos
```

### `P256/Selection/Costs.lean`

```text
D 18-33 P256.Selection.moment_budget_eventually
D 35-56 P256.Selection.coeffCost_le_exp
D 58-79 P256.Selection.gaussian_cost_bounds
```

### `P256/Submean.lean`

```text
D 27-60 P256.Submean.log_norm_le_circleAverage
D 62-82 P256.Submean.integral_abs_sin
D 84-115 P256.Submean.circleAverage_abs_im_ge
D 117-145 P256.Submean.submean_decay
D 151-203 P256.Submean.exists_gap
```

### `P256/TwoWave.lean`

```text
D 77-78 P256.TwoWave.abs_le_one_of_sq
D 263-274 P256.TwoWave.int_sep
```

### `Solution.lean`

```text
D 12-14 P256.cg_implies_conjecture1
D 16-18 P256.conjecture1
```

### `vendor/Access.lean`

```text
D 7-9 grid_bound_charge
```

### `vendor/OAI/LinearAlgebra/Determinant/Jacobi.lean`

```text
D 16-28 OAI.LinearAlgebra.Determinant.derive_prod
D 30-41 OAI.LinearAlgebra.Determinant.jacobi
```

### `vendor/OAI/LinearAlgebra/Unitriangular/Basic.lean`

```text
D 20-24 OAI.LinearAlgebra.Unitriangular OAI.LinearAlgebra.Unitriangular.below_diag_zero OAI.LinearAlgebra.Unitriangular.casesOn OAI.LinearAlgebra.Unitriangular.diag_one OAI.LinearAlgebra.Unitriangular.mk OAI.LinearAlgebra.Unitriangular.mk.noConfusion OAI.LinearAlgebra.Unitriangular.noConfusion OAI.LinearAlgebra.Unitriangular.rec OAI.LinearAlgebra.Unitriangular.recOn OAI.LinearAlgebra.Unitriangular.toMatrix
E 30-30 OAI.LinearAlgebra.Unitriangular.instCoeFunForallFinForall
D 34-36 OAI.LinearAlgebra.Unitriangular.toMatrix_injective
D 38-39 OAI.LinearAlgebra.Unitriangular.ext OAI.LinearAlgebra.Unitriangular.ext_iff
D 41-46 OAI.LinearAlgebra.Unitriangular.ext_lt
D 48-49 OAI.LinearAlgebra.Unitriangular.UpperIndex
D 51-55 OAI.LinearAlgebra.Unitriangular.ofUpper
D 57-58 OAI.LinearAlgebra.Unitriangular.ofUpper_apply
D 70-71 OAI.LinearAlgebra.Unitriangular.instOne
D 76-77 OAI.LinearAlgebra.Unitriangular.one_apply_ne
D 79-79 OAI.LinearAlgebra.Unitriangular.toMatrix_one
D 81-97 OAI.LinearAlgebra.Unitriangular.instMul
D 99-99 OAI.LinearAlgebra.Unitriangular.toMatrix_mul
D 101-102 OAI.LinearAlgebra.Unitriangular.mul_apply
D 104-107 OAI.LinearAlgebra.Unitriangular.instMonoid
D 109-110 OAI.LinearAlgebra.Unitriangular.instSubsingletonOfNatNat
D 115-116 OAI.LinearAlgebra.Unitriangular.actVec
D 128-145 OAI.LinearAlgebra.Unitriangular.leadingBlock
D 160-162 OAI.LinearAlgebra.Unitriangular.lastCol
D 164-165 OAI.LinearAlgebra.Unitriangular.lastCol_apply
D 167-168 OAI.LinearAlgebra.Unitriangular.lastCol_one
D 170-174 OAI.LinearAlgebra.Unitriangular.lastCol_mul
D 176-186 OAI.LinearAlgebra.Unitriangular.ext_lastCol
D 188-200 OAI.LinearAlgebra.Unitriangular.snoc
D 202-203 OAI.LinearAlgebra.Unitriangular.snoc_cast
D 205-206 OAI.LinearAlgebra.Unitriangular.snoc_last
D 208-210 OAI.LinearAlgebra.Unitriangular.leadingBlock_snoc
D 212-213 OAI.LinearAlgebra.Unitriangular.lastCol_snoc
D 237-242 OAI.LinearAlgebra.Unitriangular.exists_inv
D 244-246 OAI.LinearAlgebra.Unitriangular.instGroup
D 295-306 OAI.LinearAlgebra.Unitriangular.map
E 308-309 OAI.LinearAlgebra.Unitriangular.map_apply
D 375-394 OAI.LinearAlgebra.Unitriangular.scale
D 396-397 OAI.LinearAlgebra.Unitriangular.scale_apply
D 402-403 OAI.LinearAlgebra.Unitriangular.scale_one
D 405-407 OAI.LinearAlgebra.Unitriangular.scale_zero
D 412-414 OAI.LinearAlgebra.Unitriangular.map_scale
```

### `vendor/OAI/NumberTheory/ABC/Assembly/Assemble.lean`

```text
D 29-37 OAI.NumberTheory.ABC.Assembly.eventual_bound
D 39-42 OAI.NumberTheory.ABC.Assembly.log_bound
D 44-59 OAI.NumberTheory.ABC.Assembly.tall
D 68-87 OAI.NumberTheory.ABC.Assembly.data
D 92-114 OAI.NumberTheory.ABC.Assembly.decodable
D 118-139 OAI.NumberTheory.ABC.Assembly.assemble
D 141-147 OAI.NumberTheory.ABC.Assembly.obstruct
```

### `vendor/OAI/NumberTheory/ABC/Assembly/Decode.lean`

```text
D 20-33 OAI.NumberTheory.ABC.Assembly.degree
D 35-51 OAI.NumberTheory.ABC.Assembly.radius
D 53-80 OAI.NumberTheory.ABC.Assembly.masked_decode
D 82-110 OAI.NumberTheory.ABC.Assembly.packet_aspect
D 112-126 OAI.NumberTheory.ABC.Assembly.packet_size
```

### `vendor/OAI/NumberTheory/ABC/Assembly/Estimates.lean`

```text
D 15-19 OAI.NumberTheory.ABC.Scale.a_le
D 21-22 OAI.NumberTheory.ABC.Scale.inv_a
D 30-32 OAI.NumberTheory.ABC.Assembly.Plan.start_le_hub
D 34-36 OAI.NumberTheory.ABC.Assembly.Plan.start_pos
D 38-38 OAI.NumberTheory.ABC.Assembly.Plan.hub_pos
D 40-44 OAI.NumberTheory.ABC.Assembly.Plan.hub_le_far
D 46-46 OAI.NumberTheory.ABC.Assembly.Plan.far_pos
D 48-52 OAI.NumberTheory.ABC.Assembly.Plan.threshold
D 54-58 OAI.NumberTheory.ABC.Assembly.Plan.threshold'
D 60-67 OAI.NumberTheory.ABC.Assembly.Plan.budget_start
D 69-80 OAI.NumberTheory.ABC.Assembly.Plan.budget_hub
D 82-101 OAI.NumberTheory.ABC.Assembly.Plan.y_small
D 103-116 OAI.NumberTheory.ABC.Assembly.Plan.leak_start
D 118-150 OAI.NumberTheory.ABC.Assembly.Plan.leak_after
D 152-174 OAI.NumberTheory.ABC.Assembly.Plan.travel_price
D 176-206 OAI.NumberTheory.ABC.Assembly.Plan.height
```

### `vendor/OAI/NumberTheory/ABC/Assembly/Network.lean`

```text
D 23-41 OAI.NumberTheory.ABC.Assembly.Network OAI.NumberTheory.ABC.Assembly.Network.D OAI.NumberTheory.ABC.Assembly.Network.casesOn OAI.NumberTheory.ABC.Assembly.Network.dec OAI.NumberTheory.ABC.Assembly.Network.fin OAI.NumberTheory.ABC.Assembly.Network.leg OAI.NumberTheory.ABC.Assembly.Network.leg_good OAI.NumberTheory.ABC.Assembly.Network.minus OAI.NumberTheory.ABC.Assembly.Network.minus_even OAI.NumberTheory.ABC.Assembly.Network.mk OAI.NumberTheory.ABC.Assembly.Network.mk.noConfusion OAI.NumberTheory.ABC.Assembly.Network.noConfusion OAI.NumberTheory.ABC.Assembly.Network.nonempty OAI.NumberTheory.ABC.Assembly.Network.plus OAI.NumberTheory.ABC.Assembly.Network.plus_even OAI.NumberTheory.ABC.Assembly.Network.rec OAI.NumberTheory.ABC.Assembly.Network.recOn OAI.NumberTheory.ABC.Assembly.Network.via OAI.NumberTheory.ABC.Assembly.Network.via_good
D 47-52 OAI.NumberTheory.ABC.Assembly.NetworksExist
```

### `vendor/OAI/NumberTheory/ABC/Assembly/NetworkProof.lean`

```text
D 27-29 OAI.NumberTheory.ABC.Assembly.Between
D 33-51 OAI.NumberTheory.ABC.Assembly.simultaneous
D 60-73 OAI.NumberTheory.ABC.Assembly.legShuttle
D 76-95 OAI.NumberTheory.ABC.Assembly.realize
D 99-119 OAI.NumberTheory.ABC.Assembly.networksExist
```

### `vendor/OAI/NumberTheory/ABC/Assembly/Plan.lean`

```text
D 21-38 OAI.NumberTheory.ABC.Assembly.Plan OAI.NumberTheory.ABC.Assembly.Plan.A OAI.NumberTheory.ABC.Assembly.Plan.casesOn OAI.NumberTheory.ABC.Assembly.Plan.far OAI.NumberTheory.ABC.Assembly.Plan.far_grid OAI.NumberTheory.ABC.Assembly.Plan.far_hi OAI.NumberTheory.ABC.Assembly.Plan.far_lo OAI.NumberTheory.ABC.Assembly.Plan.hub OAI.NumberTheory.ABC.Assembly.Plan.hub_grid OAI.NumberTheory.ABC.Assembly.Plan.hub_hi OAI.NumberTheory.ABC.Assembly.Plan.hub_lo OAI.NumberTheory.ABC.Assembly.Plan.mk OAI.NumberTheory.ABC.Assembly.Plan.mk.noConfusion OAI.NumberTheory.ABC.Assembly.Plan.moments OAI.NumberTheory.ABC.Assembly.Plan.noConfusion OAI.NumberTheory.ABC.Assembly.Plan.rec OAI.NumberTheory.ABC.Assembly.Plan.recOn OAI.NumberTheory.ABC.Assembly.Plan.signs OAI.NumberTheory.ABC.Assembly.Plan.start OAI.NumberTheory.ABC.Assembly.Plan.start_eq
D 40-42 OAI.NumberTheory.ABC.Assembly.Plan.y
D 44-50 OAI.NumberTheory.ABC.Assembly.Fits OAI.NumberTheory.ABC.Assembly.Fits.casesOn OAI.NumberTheory.ABC.Assembly.Fits.hi OAI.NumberTheory.ABC.Assembly.Fits.lo OAI.NumberTheory.ABC.Assembly.Fits.mk OAI.NumberTheory.ABC.Assembly.Fits.q_le OAI.NumberTheory.ABC.Assembly.Fits.rec OAI.NumberTheory.ABC.Assembly.Fits.recOn OAI.NumberTheory.ABC.Assembly.Fits.two_le_q
```

### `vendor/OAI/NumberTheory/ABC/Assembly/Reduction.lean`

```text
D 24-27 OAI.NumberTheory.ABC.Assembly.assembly
D 29-31 OAI.NumberTheory.ABC.Assembly.reduction
```

### `vendor/OAI/NumberTheory/ABC/Assembly/Setup.lean`

```text
D 22-22 OAI.NumberTheory.ABC.Seed.two_le_s
D 24-24 OAI.NumberTheory.ABC.Seed.s_pos
D 26-26 OAI.NumberTheory.ABC.Seed.instNeZeroNatS
D 28-29 OAI.NumberTheory.ABC.Seed.pow_le_k
D 31-31 OAI.NumberTheory.ABC.Seed.one_le_k
D 33-33 OAI.NumberTheory.ABC.Seed.k_pos
D 35-37 OAI.NumberTheory.ABC.Seed.k_le_div
D 39-39 OAI.NumberTheory.ABC.Seed.one_le_H
D 41-41 OAI.NumberTheory.ABC.Seed.H_pos
D 47-60 OAI.NumberTheory.ABC.Assembly.exists_grid_scale
D 62-84 OAI.NumberTheory.ABC.Assembly.plan_exists
D 86-108 OAI.NumberTheory.ABC.Assembly.rounded
D 110-118 OAI.NumberTheory.ABC.Assembly.eventually_fit
```

### `vendor/OAI/NumberTheory/ABC/Assembly/Spec.lean`

```text
D 18-21 OAI.NumberTheory.ABC.Assembly.Spec
```

### `vendor/OAI/NumberTheory/ABC/Assembly/Split.lean`

```text
D 30-32 OAI.NumberTheory.ABC.Assembly.Network.R
D 34-36 OAI.NumberTheory.ABC.Assembly.Network.det_ne
D 38-40 OAI.NumberTheory.ABC.Assembly.Network.small
D 44-79 OAI.NumberTheory.ABC.Assembly.split_of_composition
D 81-90 OAI.NumberTheory.ABC.Assembly.Network.split
```

### `vendor/OAI/NumberTheory/ABC/Basic.lean`

Omitted.

### `vendor/OAI/NumberTheory/ABC/Certificate.lean`

```text
D 21-36 OAI.NumberTheory.ABC.HasCert
```

### `vendor/OAI/NumberTheory/ABC/Cost/Bonus.lean`

```text
D 17-26 OAI.NumberTheory.ABC.Cost.Bonus
```

### `vendor/OAI/NumberTheory/ABC/Cost/Copy.lean`

```text
D 23-34 OAI.NumberTheory.ABC.Cost.detector
D 36-90 OAI.NumberTheory.ABC.Cost.bonus_insert
D 92-97 OAI.NumberTheory.ABC.Cost.Scene.bonus
```

### `vendor/OAI/NumberTheory/ABC/Cost/Data.lean`

```text
D 47-74 OAI.NumberTheory.ABC.Cost.Data OAI.NumberTheory.ABC.Cost.Data.D OAI.NumberTheory.ABC.Cost.Data.Minus OAI.NumberTheory.ABC.Cost.Data.Plus OAI.NumberTheory.ABC.Cost.Data.R OAI.NumberTheory.ABC.Cost.Data.casesOn OAI.NumberTheory.ABC.Cost.Data.decD OAI.NumberTheory.ABC.Cost.Data.decMinus OAI.NumberTheory.ABC.Cost.Data.decPlus OAI.NumberTheory.ABC.Cost.Data.det_ne OAI.NumberTheory.ABC.Cost.Data.even_minus OAI.NumberTheory.ABC.Cost.Data.even_plus OAI.NumberTheory.ABC.Cost.Data.finD OAI.NumberTheory.ABC.Cost.Data.finMinus OAI.NumberTheory.ABC.Cost.Data.finPlus OAI.NumberTheory.ABC.Cost.Data.inhD OAI.NumberTheory.ABC.Cost.Data.inhMinus OAI.NumberTheory.ABC.Cost.Data.inhPlus OAI.NumberTheory.ABC.Cost.Data.minus OAI.NumberTheory.ABC.Cost.Data.mk OAI.NumberTheory.ABC.Cost.Data.mk.noConfusion OAI.NumberTheory.ABC.Cost.Data.noConfusion OAI.NumberTheory.ABC.Cost.Data.plus OAI.NumberTheory.ABC.Cost.Data.rec OAI.NumberTheory.ABC.Cost.Data.recOn OAI.NumberTheory.ABC.Cost.Data.size_minus OAI.NumberTheory.ABC.Cost.Data.size_plus OAI.NumberTheory.ABC.Cost.Data.small OAI.NumberTheory.ABC.Cost.Data.toLooseProbeData
D 90-112 OAI.NumberTheory.ABC.Cost.Data.Residue OAI.NumberTheory.ABC.Cost.Data.Residue.B OAI.NumberTheory.ABC.Cost.Data.Residue.Fminus OAI.NumberTheory.ABC.Cost.Data.Residue.Fplus OAI.NumberTheory.ABC.Cost.Data.Residue.V OAI.NumberTheory.ABC.Cost.Data.Residue.aspect OAI.NumberTheory.ABC.Cost.Data.Residue.casesOn OAI.NumberTheory.ABC.Cost.Data.Residue.decB OAI.NumberTheory.ABC.Cost.Data.Residue.decV OAI.NumberTheory.ABC.Cost.Data.Residue.decode OAI.NumberTheory.ABC.Cost.Data.Residue.finB OAI.NumberTheory.ABC.Cost.Data.Residue.finV OAI.NumberTheory.ABC.Cost.Data.Residue.inhB OAI.NumberTheory.ABC.Cost.Data.Residue.inhV OAI.NumberTheory.ABC.Cost.Data.Residue.mk OAI.NumberTheory.ABC.Cost.Data.Residue.mk.noConfusion OAI.NumberTheory.ABC.Cost.Data.Residue.noConfusion OAI.NumberTheory.ABC.Cost.Data.Residue.proj_minus OAI.NumberTheory.ABC.Cost.Data.Residue.proj_plus OAI.NumberTheory.ABC.Cost.Data.Residue.rec OAI.NumberTheory.ABC.Cost.Data.Residue.recOn OAI.NumberTheory.ABC.Cost.Data.Residue.red OAI.NumberTheory.ABC.Cost.Data.Residue.split OAI.NumberTheory.ABC.Cost.Data.Residue.π
D 118-120 OAI.NumberTheory.ABC.Cost.Data.Decodable
D 122-124 OAI.NumberTheory.ABC.Cost.Data.Tall
D 128-131 OAI.NumberTheory.ABC.Cost.NoTransport
```

### `vendor/OAI/NumberTheory/ABC/Cost/DataBasic.lean`

```text
D 34-40 OAI.NumberTheory.ABC.Cost.Data.Residue.card_B_le
D 42-53 OAI.NumberTheory.ABC.Cost.Data.Residue.left_inv_first_red
D 59-67 OAI.NumberTheory.ABC.Cost.Data.left_inv_first
D 69-82 OAI.NumberTheory.ABC.Cost.Data.left_inv_diff
```

### `vendor/OAI/NumberTheory/ABC/Cost/FinalAssembly.lean`

```text
D 34-40 OAI.NumberTheory.ABC.Cost.aspect
D 42-52 OAI.NumberTheory.ABC.Cost.PriceJump
D 54-81 OAI.NumberTheory.ABC.Cost.price_jump_of
D 83-99 OAI.NumberTheory.ABC.Cost.noTransport_of
```

### `vendor/OAI/NumberTheory/ABC/Cost/FinalNumbers.lean`

```text
E 32-32 OAI.NumberTheory.ABC.Cost.Final._aux_OAI_NumberTheory_ABC_Cost_FinalNumbers___macroRules__private_OAI_NumberTheory_ABC_Cost_FinalNumbers_0_OAI_NumberTheory_ABC_Cost_Final_termAT_1 OAI.NumberTheory.ABC.Cost.Final._aux_OAI_NumberTheory_ABC_Cost_FinalNumbers___unexpand_Dist_dist_1 OAI.NumberTheory.ABC.Cost.Final.termAT
E 33-33 OAI.NumberTheory.ABC.Cost.Final._aux_OAI_NumberTheory_ABC_Cost_FinalNumbers___macroRules__private_OAI_NumberTheory_ABC_Cost_FinalNumbers_0_OAI_NumberTheory_ABC_Cost_Final_termW_1 OAI.NumberTheory.ABC.Cost.Final._aux_OAI_NumberTheory_ABC_Cost_FinalNumbers___unexpand_OAI_NumberTheory_Transcendence_Tensor_Flat_width_1 OAI.NumberTheory.ABC.Cost.Final.termW
E 34-34 OAI.NumberTheory.ABC.Cost.Final._aux_OAI_NumberTheory_ABC_Cost_FinalNumbers___macroRules__private_OAI_NumberTheory_ABC_Cost_FinalNumbers_0_OAI_NumberTheory_ABC_Cost_Final_termΔ_1 OAI.NumberTheory.ABC.Cost.Final.termΔ
D 36-37 OAI.NumberTheory.ABC.Cost.Final.one
D 39-43 OAI.NumberTheory.ABC.Cost.Final.span
D 45-48 OAI.NumberTheory.ABC.Cost.Final.width
D 50-58 OAI.NumberTheory.ABC.Cost.Final.fee
D 60-68 OAI.NumberTheory.ABC.Cost.Final.bit
D 70-76 OAI.NumberTheory.ABC.Cost.Final.premium
D 78-81 OAI.NumberTheory.ABC.Cost.Final.rate
D 83-90 OAI.NumberTheory.ABC.Cost.Final.gain
D 92-99 OAI.NumberTheory.ABC.Cost.Final.full
D 101-120 OAI.NumberTheory.ABC.Cost.Final.mismatch
D 126-141 OAI.NumberTheory.ABC.Cost.small_step
```

### `vendor/OAI/NumberTheory/ABC/Cost/FinalSelect.lean`

```text
D 38-65 OAI.NumberTheory.ABC.Cost.Data.select_residue
```

### `vendor/OAI/NumberTheory/ABC/Cost/FocusAct.lean`

```text
D 19-32 OAI.NumberTheory.ABC.Cost.act
```

### `vendor/OAI/NumberTheory/ABC/Cost/FocusDefs.lean`

```text
D 26-28 OAI.NumberTheory.ABC.Cost.FocusIdx
D 30-31 OAI.NumberTheory.ABC.Cost.focal
D 33-35 OAI.NumberTheory.ABC.Cost.focus
D 37-45 OAI.NumberTheory.ABC.Cost.focus_map
D 47-51 OAI.NumberTheory.ABC.Cost.FocusIdx.wire_supp
D 53-57 OAI.NumberTheory.ABC.Cost.focal_supp
```

### `vendor/OAI/NumberTheory/ABC/Cost/FocusLower.lean`

```text
D 26-27 OAI.NumberTheory.ABC.Cost.Focus.block
D 29-32 OAI.NumberTheory.ABC.Cost.Focus.blocks
D 34-43 OAI.NumberTheory.ABC.Cost.Focus.block_ne
D 45-54 OAI.NumberTheory.ABC.Cost.Focus.isBlock
D 56-57 OAI.NumberTheory.ABC.Cost.Focus.atTag
D 59-67 OAI.NumberTheory.ABC.Cost.Focus.atTag_local
D 69-73 OAI.NumberTheory.ABC.Cost.Focus.atTag_get
D 79-96 OAI.NumberTheory.ABC.Cost.focus_lower
```

### `vendor/OAI/NumberTheory/ABC/Cost/FocusPlay.lean`

```text
D 31-33 OAI.NumberTheory.ABC.Cost.Focus.Output
D 35-37 OAI.NumberTheory.ABC.Cost.Focus.scene
D 45-46 OAI.NumberTheory.ABC.Cost.Focus.word
D 48-49 OAI.NumberTheory.ABC.Cost.Focus.rest
D 51-53 OAI.NumberTheory.ABC.Cost.Focus.markedTensor_split
D 55-57 OAI.NumberTheory.ABC.Cost.Focus.rest_hit
D 59-61 OAI.NumberTheory.ABC.Cost.Focus.relabel
D 63-68 OAI.NumberTheory.ABC.Cost.Focus.rest_miss
D 75-79 OAI.NumberTheory.ABC.Cost.Focus.actual
D 81-86 OAI.NumberTheory.ABC.Cost.Focus.term
D 88-91 OAI.NumberTheory.ABC.Cost.Focus.flaw
D 93-110 OAI.NumberTheory.ABC.Cost.Focus.sum_flaw
D 118-122 OAI.NumberTheory.ABC.Cost.Focus.mask
D 124-134 OAI.NumberTheory.ABC.Cost.Focus.mask_pure
D 139-160 OAI.NumberTheory.ABC.Cost.Focus.res_term
D 164-173 OAI.NumberTheory.ABC.Cost.Focus.res_hit
D 175-185 OAI.NumberTheory.ABC.Cost.Focus.res_miss
D 194-197 OAI.NumberTheory.ABC.Cost.Focus.replace
D 199-206 OAI.NumberTheory.ABC.Cost.Focus.replace_local
D 208-211 OAI.NumberTheory.ABC.Cost.Focus.rest_replace
D 215-222 OAI.NumberTheory.ABC.Cost.Focus.feed
D 224-225 OAI.NumberTheory.ABC.Cost.Focus.factorA
D 227-228 OAI.NumberTheory.ABC.Cost.Focus.factorT
D 232-233 OAI.NumberTheory.ABC.Cost.Focus.jointly
D 235-241 OAI.NumberTheory.ABC.Cost.Focus.feed_local
D 244-252 OAI.NumberTheory.ABC.Cost.Focus.factorA_at
D 255-263 OAI.NumberTheory.ABC.Cost.Focus.factorT_at
D 267-283 OAI.NumberTheory.ABC.Cost.Focus.actual_eq
D 285-296 OAI.NumberTheory.ABC.Cost.Focus.res_actual
```

### `vendor/OAI/NumberTheory/ABC/Cost/FocusResult.lean`

```text
D 31-59 OAI.NumberTheory.ABC.Cost.Focus.error
D 61-88 OAI.NumberTheory.ABC.Cost.Focus.upper
D 92-124 OAI.NumberTheory.ABC.Cost.activation
```

### `vendor/OAI/NumberTheory/ABC/Cost/FocusSpec.lean`

```text
D 41-51 OAI.NumberTheory.ABC.Cost.HasTest
D 53-84 OAI.NumberTheory.ABC.Cost.Activation
```

### `vendor/OAI/NumberTheory/ABC/Cost/Geometry.lean`

```text
D 28-49 OAI.NumberTheory.ABC.Cost.Scene.support_identity
D 51-57 OAI.NumberTheory.ABC.Cost.Scene.width_identity
D 59-66 OAI.NumberTheory.ABC.Cost.Scene.width_increment
D 68-72 OAI.NumberTheory.ABC.Cost.Scene.width_eq_perimeter
D 74-78 OAI.NumberTheory.ABC.Cost.Scene.width_upper
D 80-85 OAI.NumberTheory.ABC.Cost.Scene.width_lower
```

### `vendor/OAI/NumberTheory/ABC/Cost/LogCard.lean`

```text
D 13-16 OAI.NumberTheory.ABC.Cost.log_nat_card_prod
D 18-20 OAI.NumberTheory.ABC.Cost.log_nat_card_fun
D 22-24 OAI.NumberTheory.ABC.Cost.log_card_prod
D 26-28 OAI.NumberTheory.ABC.Cost.log_card_fun
```

### `vendor/OAI/NumberTheory/ABC/Cost/Main.lean`

```text
D 22-26 OAI.NumberTheory.ABC.Cost.prices
D 28-31 OAI.NumberTheory.ABC.Cost.price_jump
D 33-35 OAI.NumberTheory.ABC.Cost.no_transport
```

### `vendor/OAI/NumberTheory/ABC/Cost/MarkedResult.lean`

```text
E 41-41 OAI.NumberTheory.ABC.Cost.MarkedBound._aux_OAI_NumberTheory_ABC_Cost_MarkedResult___macroRules__private_OAI_NumberTheory_ABC_Cost_MarkedResult_0_OAI_NumberTheory_ABC_Cost_MarkedBound_termExtendK_1 OAI.NumberTheory.ABC.Cost.MarkedBound._aux_OAI_NumberTheory_ABC_Cost_MarkedResult___unexpand_Algebra_algebraMap_1 OAI.NumberTheory.ABC.Cost.MarkedBound.termExtendK
D 43-46 OAI.NumberTheory.ABC.Cost.MarkedBound.distinguished
D 50-99 OAI.NumberTheory.ABC.Cost.MarkedBound.price_difference
D 103-115 OAI.NumberTheory.ABC.Cost.MarkedBound.diff_abv
D 117-129 OAI.NumberTheory.ABC.Cost.MarkedBound.abv_intCast_le
D 131-142 OAI.NumberTheory.ABC.Cost.MarkedBound.transport_abv
D 144-158 OAI.NumberTheory.ABC.Cost.MarkedBound.stack_abv
D 160-172 OAI.NumberTheory.ABC.Cost.MarkedBound.distinguished_abv
D 174-190 OAI.NumberTheory.ABC.Cost.MarkedBound.U_abv
D 192-205 OAI.NumberTheory.ABC.Cost.MarkedBound.old_abv
D 207-221 OAI.NumberTheory.ABC.Cost.MarkedBound.markedTensor_cost
D 225-267 OAI.NumberTheory.ABC.Cost.MarkedBound.size_bound
D 271-298 OAI.NumberTheory.ABC.Cost.MarkedBound.price_first
D 304-313 OAI.NumberTheory.ABC.Cost.markedBound
```

### `vendor/OAI/NumberTheory/ABC/Cost/MarkedSpec.lean`

```text
D 32-35 OAI.NumberTheory.ABC.Cost.markingCost
D 37-39 OAI.NumberTheory.ABC.Cost.intercept
D 41-43 OAI.NumberTheory.ABC.Cost.threshold
D 45-56 OAI.NumberTheory.ABC.Cost.MarkedBound
```

### `vendor/OAI/NumberTheory/ABC/Cost/MarkedTensor.lean`

```text
D 22-24 OAI.NumberTheory.ABC.Cost.wave
D 26-29 OAI.NumberTheory.ABC.Cost.markedTensor
D 31-35 OAI.NumberTheory.ABC.Cost.wave_supp
D 37-44 OAI.NumberTheory.ABC.Cost.markedTensor_eq_mul_prod_erase
D 46-50 OAI.NumberTheory.ABC.Cost.markedTensor_map
D 52-55 OAI.NumberTheory.ABC.Cost.markedTensor_sub
```

### `vendor/OAI/NumberTheory/ABC/Cost/MarkedTools.lean`

```text
D 24-54 OAI.NumberTheory.ABC.Cost.markedTensor_pigeonhole
D 59-74 OAI.NumberTheory.ABC.Cost.markedTensor_abv
D 76-99 OAI.NumberTheory.ABC.Cost.markedTensor_price_le
```

### `vendor/OAI/NumberTheory/ABC/Cost/ProbeRank.lean`

```text
D 23-45 OAI.NumberTheory.ABC.Cost.leftInverse_detect
D 47-62 OAI.NumberTheory.ABC.Cost.leftInverse_of_kronecker
D 64-78 OAI.NumberTheory.ABC.Cost.leftInverse_sub
```

### `vendor/OAI/NumberTheory/ABC/Cost/RestoreDecoder.lean`

```text
D 33-35 OAI.NumberTheory.ABC.Cost.Restore.sum_left
D 37-48 OAI.NumberTheory.ABC.Cost.Restore.split_tail
D 52-59 OAI.NumberTheory.ABC.Cost.Restore.Robust
D 61-82 OAI.NumberTheory.ABC.Cost.Restore.decode_minus
D 86-90 OAI.NumberTheory.ABC.Cost.Restore.Robust.zero
D 92-108 OAI.NumberTheory.ABC.Cost.Restore.restoring_decoder
```

### `vendor/OAI/NumberTheory/ABC/Cost/RestoreResult.lean`

```text
D 23-28 OAI.NumberTheory.ABC.Cost.isStack
D 30-52 OAI.NumberTheory.ABC.Cost.cheap_error
D 56-92 OAI.NumberTheory.ABC.Cost.testSpec
```

### `vendor/OAI/NumberTheory/ABC/Cost/RestoreRoute.lean`

```text
D 24-26 OAI.NumberTheory.ABC.Cost.Restore.quad
D 47-52 OAI.NumberTheory.ABC.Cost.Restore.route
D 56-104 OAI.NumberTheory.ABC.Cost.Restore.route_res
```

### `vendor/OAI/NumberTheory/ABC/Cost/RestoreSpec.lean`

```text
D 28-39 OAI.NumberTheory.ABC.Cost.TestSpec
```

### `vendor/OAI/NumberTheory/ABC/Cost/RestoreTest.lean`

```text
E 32-32 OAI.NumberTheory.ABC.Cost.Restore._aux_OAI_NumberTheory_ABC_Cost_RestoreTest___macroRules__private_OAI_NumberTheory_ABC_Cost_RestoreTest_0_OAI_NumberTheory_ABC_Cost_Restore_termN__1 OAI.NumberTheory.ABC.Cost.Restore.termN_
E 33-33 OAI.NumberTheory.ABC.Cost.Restore._aux_OAI_NumberTheory_ABC_Cost_RestoreTest___macroRules__private_OAI_NumberTheory_ABC_Cost_RestoreTest_0_OAI_NumberTheory_ABC_Cost_Restore_termTag_1 OAI.NumberTheory.ABC.Cost.Restore.termTag
E 34-34 OAI.NumberTheory.ABC.Cost.Restore._aux_OAI_NumberTheory_ABC_Cost_RestoreTest___macroRules__private_OAI_NumberTheory_ABC_Cost_RestoreTest_0_OAI_NumberTheory_ABC_Cost_Restore_termBase_1 OAI.NumberTheory.ABC.Cost.Restore.termBase
E 35-35 OAI.NumberTheory.ABC.Cost.Restore._aux_OAI_NumberTheory_ABC_Cost_RestoreTest___macroRules__private_OAI_NumberTheory_ABC_Cost_RestoreTest_0_OAI_NumberTheory_ABC_Cost_Restore_termDec_1 OAI.NumberTheory.ABC.Cost.Restore.termDec
D 37-44 OAI.NumberTheory.ABC.Cost.Restore.IsStack
D 46-48 OAI.NumberTheory.ABC.Cost.Restore.IsStack.zero
D 50-52 OAI.NumberTheory.ABC.Cost.Restore.feed
D 54-56 OAI.NumberTheory.ABC.Cost.Restore.readKernel
D 65-94 OAI.NumberTheory.ABC.Cost.Restore.test_error
```

### `vendor/OAI/NumberTheory/ABC/Cost/Scene.lean`

```text
D 20-25 OAI.NumberTheory.ABC.Cost.Scene OAI.NumberTheory.ABC.Cost.Scene.casesOn OAI.NumberTheory.ABC.Cost.Scene.g OAI.NumberTheory.ABC.Cost.Scene.gone OAI.NumberTheory.ABC.Cost.Scene.mk OAI.NumberTheory.ABC.Cost.Scene.mk.noConfusion OAI.NumberTheory.ABC.Cost.Scene.noConfusion OAI.NumberTheory.ABC.Cost.Scene.rec OAI.NumberTheory.ABC.Cost.Scene.recOn OAI.NumberTheory.ABC.Cost.Scene.t OAI.NumberTheory.ABC.Cost.Scene.th
D 29-29 OAI.NumberTheory.ABC.Cost.Scene.pt
D 33-34 OAI.NumberTheory.ABC.Cost.Scene.A
D 36-37 OAI.NumberTheory.ABC.Cost.Scene.L
D 39-40 OAI.NumberTheory.ABC.Cost.Scene.M
D 42-43 OAI.NumberTheory.ABC.Cost.Scene.T
D 45-45 OAI.NumberTheory.ABC.Cost.Scene.sites
D 47-47 OAI.NumberTheory.ABC.Cost.Scene.A_mem
D 49-49 OAI.NumberTheory.ABC.Cost.Scene.L_mem
D 51-51 OAI.NumberTheory.ABC.Cost.Scene.M_mem
D 53-53 OAI.NumberTheory.ABC.Cost.Scene.T_mem
D 55-55 OAI.NumberTheory.ABC.Cost.Scene.sites_nonempty
D 57-57 OAI.NumberTheory.ABC.Cost.Scene.L0
D 59-59 OAI.NumberTheory.ABC.Cost.Scene.M0
D 61-62 OAI.NumberTheory.ABC.Cost.Scene.flat
D 64-66 OAI.NumberTheory.ABC.Cost.Scene.flip
D 68-71 OAI.NumberTheory.ABC.Cost.Scene.mid_L
D 73-76 OAI.NumberTheory.ABC.Cost.Scene.mid_M
D 78-81 OAI.NumberTheory.ABC.Cost.Scene.dist_pt
D 83-86 OAI.NumberTheory.ABC.Cost.Scene.dist_AT
D 88-90 OAI.NumberTheory.ABC.Cost.Scene.dist_LM
D 92-94 OAI.NumberTheory.ABC.Cost.Scene.dist_AL0
D 96-98 OAI.NumberTheory.ABC.Cost.Scene.dist_M0T
D 100-102 OAI.NumberTheory.ABC.Cost.Scene.dist_AL
D 104-106 OAI.NumberTheory.ABC.Cost.Scene.dist_MT
D 108-110 OAI.NumberTheory.ABC.Cost.Scene.dist_AM
D 112-114 OAI.NumberTheory.ABC.Cost.Scene.dist_flip_AL
D 116-118 OAI.NumberTheory.ABC.Cost.Scene.dist_flip_MT
D 120-128 OAI.NumberTheory.ABC.Cost.Scene.gap
D 130-132 OAI.NumberTheory.ABC.Cost.Scene.al
D 134-136 OAI.NumberTheory.ABC.Cost.Scene.mt
D 138-141 OAI.NumberTheory.ABC.Cost.Scene.mt'
D 143-148 OAI.NumberTheory.ABC.Cost.Scene.am
D 150-155 OAI.NumberTheory.ABC.Cost.Scene.ofScale
```

### `vendor/OAI/NumberTheory/ABC/Cost/Stack.lean`

```text
D 20-22 OAI.NumberTheory.ABC.Scale.scene
D 31-31 OAI.NumberTheory.ABC.Cost.Data.MinusN
D 32-32 OAI.NumberTheory.ABC.Cost.Data.PlusN
D 33-33 OAI.NumberTheory.ABC.Cost.Data.DN
D 35-36 OAI.NumberTheory.ABC.Cost.Data.MLeg
D 38-39 OAI.NumberTheory.ABC.Cost.Data.Base
D 41-42 OAI.NumberTheory.ABC.Cost.Data.X
D 44-47 OAI.NumberTheory.ABC.Cost.Data.baseLayout
D 49-50 OAI.NumberTheory.ABC.Cost.Data.layout
D 52-53 OAI.NumberTheory.ABC.Cost.Data.Blocks
D 55-61 OAI.NumberTheory.ABC.Cost.Data.stack
D 63-65 OAI.NumberTheory.ABC.Cost.Data.old
D 67-69 OAI.NumberTheory.ABC.Cost.Data.spike
D 71-73 OAI.NumberTheory.ABC.Cost.Data.U
D 75-77 OAI.NumberTheory.ABC.Cost.Data.C
D 79-85 OAI.NumberTheory.ABC.Cost.Data.P
D 89-94 OAI.NumberTheory.ABC.Cost.Data.layout_supp
E 96-100 OAI.NumberTheory.ABC.Cost.Data.stack_apply
D 102-110 OAI.NumberTheory.ABC.Cost.Data.map_stack_apply
```

### `vendor/OAI/NumberTheory/ABC/Cost/StackBoundApply.lean`

```text
D 17-26 OAI.NumberTheory.ABC.Cost.StackBound.mirror
D 28-72 OAI.NumberTheory.ABC.Cost.StackBound.loss
D 74-80 OAI.NumberTheory.ABC.Cost.StackBound.balanced_pi
D 82-86 OAI.NumberTheory.ABC.Cost.StackBound.log_card
D 90-91 OAI.NumberTheory.ABC.Cost.StackBound.transport
D 93-101 OAI.NumberTheory.ABC.Cost.StackBound.transport_inv
D 104-111 OAI.NumberTheory.ABC.Cost.StackBound.drop_dec
D 113-127 OAI.NumberTheory.ABC.Cost.StackBound.block
D 129-135 OAI.NumberTheory.ABC.Cost.StackBound.copied
D 137-139 OAI.NumberTheory.ABC.Cost.StackBound.bench_eq
D 141-153 OAI.NumberTheory.ABC.Cost.StackBound.fee_loss
D 155-168 OAI.NumberTheory.ABC.Cost.StackBound.inRange
D 174-189 OAI.NumberTheory.ABC.Cost.boundSpec
```

### `vendor/OAI/NumberTheory/ABC/Cost/StackBoundInterface.lean`

```text
D 21-25 OAI.NumberTheory.ABC.Cost.Data.InRange OAI.NumberTheory.ABC.Cost.Data.InRange.casesOn OAI.NumberTheory.ABC.Cost.Data.InRange.lower OAI.NumberTheory.ABC.Cost.Data.InRange.mk OAI.NumberTheory.ABC.Cost.Data.InRange.ne OAI.NumberTheory.ABC.Cost.Data.InRange.rec OAI.NumberTheory.ABC.Cost.Data.InRange.recOn OAI.NumberTheory.ABC.Cost.Data.InRange.upper
D 29-35 OAI.NumberTheory.ABC.Cost.BoundSpec
```

### `vendor/OAI/NumberTheory/ABC/Cost/StackBoundProof.lean`

```text
D 34-36 OAI.NumberTheory.ABC.Cost.StackBound.val_wire_dist
D 38-78 OAI.NumberTheory.ABC.Cost.StackBound.upper
D 80-82 OAI.NumberTheory.ABC.Cost.StackBound.carrierLayout
D 84-87 OAI.NumberTheory.ABC.Cost.StackBound.carrier
D 89-113 OAI.NumberTheory.ABC.Cost.StackBound.extract
D 115-159 OAI.NumberTheory.ABC.Cost.StackBound.retrieve
D 161-176 OAI.NumberTheory.ABC.Cost.StackBound.val_inj
D 178-206 OAI.NumberTheory.ABC.Cost.StackBound.flat
D 208-221 OAI.NumberTheory.ABC.Cost.StackBound.convex
D 223-247 OAI.NumberTheory.ABC.Cost.StackBound.stackBound
```

### `vendor/OAI/NumberTheory/ABC/Cost/StackBoundSpec.lean`

```text
D 28-32 OAI.NumberTheory.ABC.Cost.StackBound.Shape
D 34-39 OAI.NumberTheory.ABC.Cost.StackBound.layout
D 41-45 OAI.NumberTheory.ABC.Cost.StackBound.fee
D 47-50 OAI.NumberTheory.ABC.Cost.StackBound.benchmark
D 52-54 OAI.NumberTheory.ABC.Cost.StackBound.Copied
D 56-58 OAI.NumberTheory.ABC.Cost.StackBound.Balanced
D 62-64 OAI.NumberTheory.ABC.Cost.StackBound.HasLeftInv
D 68-80 OAI.NumberTheory.ABC.Cost.StackBound.Block OAI.NumberTheory.ABC.Cost.StackBound.Block.bal_in OAI.NumberTheory.ABC.Cost.StackBound.Block.bal_out OAI.NumberTheory.ABC.Cost.StackBound.Block.card_eq OAI.NumberTheory.ABC.Cost.StackBound.Block.casesOn OAI.NumberTheory.ABC.Cost.StackBound.Block.entry OAI.NumberTheory.ABC.Cost.StackBound.Block.full_probe OAI.NumberTheory.ABC.Cost.StackBound.Block.full_transport OAI.NumberTheory.ABC.Cost.StackBound.Block.mk OAI.NumberTheory.ABC.Cost.StackBound.Block.rec OAI.NumberTheory.ABC.Cost.StackBound.Block.recOn
D 82-90 OAI.NumberTheory.ABC.Cost.StackBound.Mirror OAI.NumberTheory.ABC.Cost.StackBound.Mirror.al OAI.NumberTheory.ABC.Cost.StackBound.Mirror.casesOn OAI.NumberTheory.ABC.Cost.StackBound.Mirror.l_mid OAI.NumberTheory.ABC.Cost.StackBound.Mirror.lm OAI.NumberTheory.ABC.Cost.StackBound.Mirror.m_mid OAI.NumberTheory.ABC.Cost.StackBound.Mirror.mk OAI.NumberTheory.ABC.Cost.StackBound.Mirror.mt OAI.NumberTheory.ABC.Cost.StackBound.Mirror.path OAI.NumberTheory.ABC.Cost.StackBound.Mirror.rec OAI.NumberTheory.ABC.Cost.StackBound.Mirror.recOn
D 92-111 OAI.NumberTheory.ABC.Cost.StackBound.Spec
```

### `vendor/OAI/NumberTheory/ABC/Cost/Switch.lean`

```text
D 21-68 OAI.NumberTheory.ABC.Cost.switch
D 72-101 OAI.NumberTheory.ABC.Cost.switch_estimate
D 103-115 OAI.NumberTheory.ABC.Cost.sublinear
D 117-167 OAI.NumberTheory.ABC.Cost.copy_filter_bound
```

### `vendor/OAI/NumberTheory/ABC/Cost/Tail.lean`

```text
D 22-26 OAI.NumberTheory.ABC.Cost.tail
D 28-31 OAI.NumberTheory.ABC.Cost.TailIdx
D 33-42 OAI.NumberTheory.ABC.Cost.tailTensor
```

### `vendor/OAI/NumberTheory/ABC/Cost/TailCuts.lean`

```text
D 27-29 OAI.NumberTheory.ABC.Cost.hcut
D 31-33 OAI.NumberTheory.ABC.Cost.vcut
D 47-78 OAI.NumberTheory.ABC.Cost.rank_hcut_tail
D 80-88 OAI.NumberTheory.ABC.Cost.rank_of_rows
D 90-98 OAI.NumberTheory.ABC.Cost.rank_vcut_tail
```

### `vendor/OAI/NumberTheory/ABC/Cost/TailRectangle.lean`

```text
D 35-36 OAI.NumberTheory.ABC.Cost.UpperPrice.quad
D 38-41 OAI.NumberTheory.ABC.Cost.UpperPrice.map_quad
D 48-55 OAI.NumberTheory.ABC.Cost.UpperPrice.cheap_horizontal
D 57-64 OAI.NumberTheory.ABC.Cost.UpperPrice.cheap_vertical
D 66-106 OAI.NumberTheory.ABC.Cost.UpperPrice.cheap_mid
D 108-122 OAI.NumberTheory.ABC.Cost.UpperPrice.move
D 124-135 OAI.NumberTheory.ABC.Cost.UpperPrice.cheap_rectangle
```

### `vendor/OAI/NumberTheory/ABC/Cost/TailResult.lean`

```text
D 17-18 OAI.NumberTheory.ABC.Cost.thresh
D 20-21 OAI.NumberTheory.ABC.Cost.labelCost
D 23-24 OAI.NumberTheory.ABC.Cost.adjust
D 26-27 OAI.NumberTheory.ABC.Cost.vertical
D 29-33 OAI.NumberTheory.ABC.Cost.common_rate
D 35-50 OAI.NumberTheory.ABC.Cost.rate_with_labels
D 52-59 OAI.NumberTheory.ABC.Cost.net_rate
D 61-74 OAI.NumberTheory.ABC.Cost.net
D 76-81 OAI.NumberTheory.ABC.Cost.budget
D 86-88 OAI.NumberTheory.ABC.Cost.stack
D 90-109 OAI.NumberTheory.ABC.Cost.horizontal_rank
D 111-119 OAI.NumberTheory.ABC.Cost.vertical_rank
D 121-124 OAI.NumberTheory.ABC.Cost.aspect
D 126-134 OAI.NumberTheory.ABC.Cost.tailSpec
```

### `vendor/OAI/NumberTheory/ABC/Cost/TailSpec.lean`

```text
D 23-39 OAI.NumberTheory.ABC.Cost.TailSpec
```

### `vendor/OAI/NumberTheory/ABC/Cost/TailSplit.lean`

```text
D 20-22 OAI.NumberTheory.ABC.Cost.vcat
D 24-37 OAI.NumberTheory.ABC.Cost.HasSplit
```

### `vendor/OAI/NumberTheory/ABC/Cost/TailStackRank.lean`

```text
D 41-45 OAI.NumberTheory.ABC.Cost.vcat_sum
D 49-57 OAI.NumberTheory.ABC.Cost.rank_sum_sets
D 61-72 OAI.NumberTheory.ABC.Cost.rank_vcat
D 74-88 OAI.NumberTheory.ABC.Cost.rank_prod
D 92-104 OAI.NumberTheory.ABC.Cost.rank_vcat_prod
D 106-134 OAI.NumberTheory.ABC.Cost.rank_piece
D 136-168 OAI.NumberTheory.ABC.Cost.rank_outer
D 170-191 OAI.NumberTheory.ABC.Cost.HasSplit.rank_stack_tail
```

### `vendor/OAI/NumberTheory/ABC/Cost/UpperBasic.lean`

```text
D 26-27 OAI.NumberTheory.ABC.Cost.UpperPrice.Cheap.mono
D 29-30 OAI.NumberTheory.ABC.Cost.UpperPrice.Cheap.res
D 32-34 OAI.NumberTheory.ABC.Cost.UpperPrice.Cheap.tmul
D 36-38 OAI.NumberTheory.ABC.Cost.UpperPrice.Cheap.tpow
D 45-48 OAI.NumberTheory.ABC.Cost.UpperPrice.Cheap.neg
D 50-52 OAI.NumberTheory.ABC.Cost.UpperPrice.Cheap.pull
D 54-56 OAI.NumberTheory.ABC.Cost.UpperPrice.Cheap.of_pull
D 64-70 OAI.NumberTheory.ABC.Cost.UpperPrice.Cheap.of_pull_contract
D 74-81 OAI.NumberTheory.ABC.Cost.UpperPrice.Cheap.add
D 83-86 OAI.NumberTheory.ABC.Cost.UpperPrice.Cheap.sub
```

### `vendor/OAI/NumberTheory/ABC/Cost/UpperCold.lean`

```text
D 18-24 OAI.NumberTheory.ABC.Cost.price_val_wire
D 26-33 OAI.NumberTheory.ABC.Cost.price_val_wire_le
```

### `vendor/OAI/NumberTheory/ABC/Cost/UpperDefs.lean`

```text
D 33-53 OAI.NumberTheory.ABC.Cost.UpperPrice OAI.NumberTheory.ABC.Cost.UpperPrice.Cheap OAI.NumberTheory.ABC.Cost.UpperPrice.casesOn OAI.NumberTheory.ABC.Cost.UpperPrice.mk OAI.NumberTheory.ABC.Cost.UpperPrice.mk.noConfusion OAI.NumberTheory.ABC.Cost.UpperPrice.mono' OAI.NumberTheory.ABC.Cost.UpperPrice.noConfusion OAI.NumberTheory.ABC.Cost.UpperPrice.rec OAI.NumberTheory.ABC.Cost.UpperPrice.recOn OAI.NumberTheory.ABC.Cost.UpperPrice.res' OAI.NumberTheory.ABC.Cost.UpperPrice.sum OAI.NumberTheory.ABC.Cost.UpperPrice.tmul' OAI.NumberTheory.ABC.Cost.UpperPrice.tpi OAI.NumberTheory.ABC.Cost.UpperPrice.wire OAI.NumberTheory.ABC.Cost.UpperPrice.zero
D 59-65 OAI.NumberTheory.ABC.Cost.UpperPrice.HasMid
D 69-84 OAI.NumberTheory.ABC.Cost.UpperPrice.Recovers OAI.NumberTheory.ABC.Cost.UpperPrice.Recovers.casesOn OAI.NumberTheory.ABC.Cost.UpperPrice.Recovers.mid OAI.NumberTheory.ABC.Cost.UpperPrice.Recovers.mk OAI.NumberTheory.ABC.Cost.UpperPrice.Recovers.rec OAI.NumberTheory.ABC.Cost.UpperPrice.Recovers.recOn OAI.NumberTheory.ABC.Cost.UpperPrice.Recovers.recover OAI.NumberTheory.ABC.Cost.UpperPrice.Recovers.reduce
D 90-94 OAI.NumberTheory.ABC.Cost.Recovery
```

### `vendor/OAI/NumberTheory/ABC/Cost/UpperLift.lean`

```text
D 41-43 OAI.NumberTheory.ABC.Cost.Lift.comp_tmul
D 45-47 OAI.NumberTheory.ABC.Cost.Lift.comp_tpi
D 49-52 OAI.NumberTheory.ABC.Cost.Lift.comp_wire
D 54-57 OAI.NumberTheory.ABC.Cost.Lift.comp_sum
D 61-69 OAI.NumberTheory.ABC.Cost.Lift.lift_pure
E 79-79 OAI.NumberTheory.ABC.Cost.Lift._aux_OAI_NumberTheory_ABC_Cost_UpperLift___macroRules__private_OAI_NumberTheory_ABC_Cost_UpperLift_0_OAI_NumberTheory_ABC_Cost_Lift_termιₐ__1 OAI.NumberTheory.ABC.Cost.Lift.termιₐ_
D 81-82 OAI.NumberTheory.ABC.Cost.Lift.av_le_one
D 85-121 OAI.NumberTheory.ABC.Cost.Lift.upperPrice
D 134-138 OAI.NumberTheory.ABC.Cost.Lift.val_nonneg
D 141-155 OAI.NumberTheory.ABC.Cost.Lift.val_sub_nonpos
D 158-170 OAI.NumberTheory.ABC.Cost.Lift.val_lift_le
D 178-193 OAI.NumberTheory.ABC.Cost.Lift.hasMid
D 196-232 OAI.NumberTheory.ABC.Cost.Lift.exists_recovers
```

### `vendor/OAI/NumberTheory/ABC/Cost/UpperMatrix.lean`

```text
D 12-32 OAI.NumberTheory.ABC.Cost.res_matrix
D 34-39 OAI.NumberTheory.ABC.Cost.one_wire
D 41-47 OAI.NumberTheory.ABC.Cost.UpperPrice.matrix
D 50-51 OAI.NumberTheory.ABC.Cost.eq_zero_of_rank_eq_zero
D 53-61 OAI.NumberTheory.ABC.Cost.UpperPrice.matrix_of_rank_le
```

### `vendor/OAI/NumberTheory/ABC/Cost/UpperRecovery.lean`

```text
D 47-76 OAI.NumberTheory.ABC.Cost.eventually_close
D 78-94 OAI.NumberTheory.ABC.Cost.log_av_le
D 96-103 OAI.NumberTheory.ABC.Cost.eventually_unit_entry
D 106-133 OAI.NumberTheory.ABC.Cost.eventually_recovers
D 136-152 OAI.NumberTheory.ABC.Cost.recovery_of_productFormulaAt
```

### `vendor/OAI/NumberTheory/ABC/Decoder/Block.lean`

```text
D 21-23 OAI.NumberTheory.ABC.Decoder.joinAddEquiv
D 28-30 OAI.NumberTheory.ABC.Decoder.curry_joinAddEquiv
D 32-34 OAI.NumberTheory.ABC.Decoder.joinAddEquiv_curry
D 39-47 OAI.NumberTheory.ABC.Decoder.sum_mapDomain_mk
D 49-54 OAI.NumberTheory.ABC.Decoder.weight_eq_sum_curry
D 56-60 OAI.NumberTheory.ABC.Decoder.weight_joinAddEquiv
D 70-73 OAI.NumberTheory.ABC.Decoder.prod_rename_monomial
D 75-87 OAI.NumberTheory.ABC.Decoder.coeff_prod_rename
```

### `vendor/OAI/NumberTheory/ABC/Decoder/Count.lean`

```text
D 25-30 OAI.NumberTheory.ABC.Decoder.Ambient.pop
D 32-52 OAI.NumberTheory.ABC.Decoder.ratio
D 56-67 OAI.NumberTheory.ABC.Decoder.Ambient.dim
D 69-79 OAI.NumberTheory.ABC.Decoder.pow_small
D 81-97 OAI.NumberTheory.ABC.Decoder.Aperture.grow
```

### `vendor/OAI/NumberTheory/ABC/Decoder/Decode.lean`

```text
D 26-36 OAI.NumberTheory.ABC.Decoder.HasDecode
```

### `vendor/OAI/NumberTheory/ABC/Decoder/Group.lean`

```text
D 21-22 OAI.NumberTheory.ABC.Decoder.entry_ext
D 24-26 OAI.NumberTheory.ABC.Decoder.entry_ofEntry
D 28-29 OAI.NumberTheory.ABC.Decoder.ofEntry_entry
D 31-32 OAI.NumberTheory.ABC.Decoder.entry_map
D 34-35 OAI.NumberTheory.ABC.Decoder.entry_one
D 37-61 OAI.NumberTheory.ABC.Decoder.entry_mul
D 65-66 OAI.NumberTheory.ABC.Decoder.Root.mat_elem
D 68-72 OAI.NumberTheory.ABC.Decoder.Root.entry_elem
D 74-76 OAI.NumberTheory.ABC.Decoder.Root.elem_zero
D 78-79 OAI.NumberTheory.ABC.Decoder.Root.elem_add
D 81-83 OAI.NumberTheory.ABC.Decoder.Root.elem_neg
D 85-87 OAI.NumberTheory.ABC.Decoder.Root.map_elem
D 91-93 OAI.NumberTheory.ABC.Decoder.entry_simple
D 95-95 OAI.NumberTheory.ABC.Decoder.simple_zero
D 97-99 OAI.NumberTheory.ABC.Decoder.simple_add
D 101-102 OAI.NumberTheory.ABC.Decoder.simple_neg
D 104-106 OAI.NumberTheory.ABC.Decoder.map_simple
D 110-112 OAI.NumberTheory.ABC.Decoder.entry_central
D 121-123 OAI.NumberTheory.ABC.Decoder.map_central
D 125-134 OAI.NumberTheory.ABC.Decoder.entry_central_mul
D 136-145 OAI.NumberTheory.ABC.Decoder.entry_mul_central
D 147-149 OAI.NumberTheory.ABC.Decoder.central_comm
```

### `vendor/OAI/NumberTheory/ABC/Decoder/GroupDefs.lean`

```text
D 23-24 OAI.NumberTheory.ABC.Decoder.G
D 26-31 OAI.NumberTheory.ABC.Decoder.Root OAI.NumberTheory.ABC.Decoder.Root.casesOn OAI.NumberTheory.ABC.Decoder.Root.ext OAI.NumberTheory.ABC.Decoder.Root.ext_iff OAI.NumberTheory.ABC.Decoder.Root.i OAI.NumberTheory.ABC.Decoder.Root.j OAI.NumberTheory.ABC.Decoder.Root.lt OAI.NumberTheory.ABC.Decoder.Root.mk OAI.NumberTheory.ABC.Decoder.Root.mk.noConfusion OAI.NumberTheory.ABC.Decoder.Root.noConfusion OAI.NumberTheory.ABC.Decoder.Root.rec OAI.NumberTheory.ABC.Decoder.Root.recOn OAI.NumberTheory.ABC.Decoder.instDecidableEqRoot OAI.NumberTheory.ABC.Decoder.instDecidableEqRoot.decEq
D 33-34 OAI.NumberTheory.ABC.Decoder.instFintypeRoot
D 36-38 OAI.NumberTheory.ABC.Decoder.Root.simple
D 40-42 OAI.NumberTheory.ABC.Decoder.Root.top
D 44-45 OAI.NumberTheory.ABC.Decoder.Root.step
D 47-49 OAI.NumberTheory.ABC.Decoder.entry
D 51-53 OAI.NumberTheory.ABC.Decoder.G.ofEntry
D 55-67 OAI.NumberTheory.ABC.Decoder.Root.elem
D 69-70 OAI.NumberTheory.ABC.Decoder.simple
D 72-73 OAI.NumberTheory.ABC.Decoder.central
```

### `vendor/OAI/NumberTheory/ABC/Decoder/Inflate.lean`

```text
D 29-32 OAI.NumberTheory.ABC.Decoder.inBlocks
D 34-37 OAI.NumberTheory.ABC.Decoder.inBlocks_rename
D 39-41 OAI.NumberTheory.ABC.Decoder.substMatrix
D 45-47 OAI.NumberTheory.ABC.Decoder.joint
D 49-51 OAI.NumberTheory.ABC.Decoder.joint_injective
D 53-60 OAI.NumberTheory.ABC.Decoder.jointAction
D 62-64 OAI.NumberTheory.ABC.Decoder.coeffRow
D 66-69 OAI.NumberTheory.ABC.Decoder.coeffRow_sub
D 73-85 OAI.NumberTheory.ABC.Decoder.sum_joint
D 87-96 OAI.NumberTheory.ABC.Decoder.coeffRow_translate
D 100-113 OAI.NumberTheory.ABC.Decoder.pairing_zero
D 115-118 OAI.NumberTheory.ABC.Decoder.testMonomial
D 120-124 OAI.NumberTheory.ABC.Decoder.inflate
D 126-135 OAI.NumberTheory.ABC.Decoder.pairing_test
D 139-150 OAI.NumberTheory.ABC.Decoder.pairing_product
D 152-177 OAI.NumberTheory.ABC.Decoder.inflate_correct
```

### `vendor/OAI/NumberTheory/ABC/Decoder/JetDecode.lean`

```text
D 30-32 OAI.NumberTheory.ABC.Decoder.channelWt
D 34-39 OAI.NumberTheory.ABC.Decoder.weight_channelWt
D 41-46 OAI.NumberTheory.ABC.Decoder.test_deg
D 48-59 OAI.NumberTheory.ABC.Decoder.support_tested
D 61-84 OAI.NumberTheory.ABC.Decoder.joint_budget
D 89-94 OAI.NumberTheory.ABC.Decoder.Residual
D 96-121 OAI.NumberTheory.ABC.Decoder.readJets
```

### `vendor/OAI/NumberTheory/ABC/Decoder/Main.lean`

```text
D 17-19 OAI.NumberTheory.ABC.Decoder.decoder
```

### `vendor/OAI/NumberTheory/ABC/Decoder/Orbit.lean`

```text
D 34-37 OAI.NumberTheory.ABC.Decoder.centerVar
D 39-62 OAI.NumberTheory.ABC.Decoder.Orbit OAI.NumberTheory.ABC.Decoder.Orbit.casesOn OAI.NumberTheory.ABC.Decoder.Orbit.center OAI.NumberTheory.ABC.Decoder.Orbit.deg OAI.NumberTheory.ABC.Decoder.Orbit.line OAI.NumberTheory.ABC.Decoder.Orbit.mk OAI.NumberTheory.ABC.Decoder.Orbit.mk.noConfusion OAI.NumberTheory.ABC.Decoder.Orbit.noConfusion OAI.NumberTheory.ABC.Decoder.Orbit.point OAI.NumberTheory.ABC.Decoder.Orbit.rec OAI.NumberTheory.ABC.Decoder.Orbit.recOn OAI.NumberTheory.ABC.Decoder.Orbit.tri
D 64-66 OAI.NumberTheory.ABC.Decoder.OrbitStatement
```

### `vendor/OAI/NumberTheory/ABC/Decoder/OrbitNormal.lean`

```text
D 41-43 OAI.NumberTheory.ABC.Decoder.NormalForm.IsL
D 45-47 OAI.NumberTheory.ABC.Decoder.NormalForm.IsH
D 53-56 OAI.NumberTheory.ABC.Decoder.NormalForm.IsH.one
D 58-60 OAI.NumberTheory.ABC.Decoder.NormalForm.IsL.map
D 62-64 OAI.NumberTheory.ABC.Decoder.NormalForm.IsH.map
D 66-73 OAI.NumberTheory.ABC.Decoder.NormalForm.IsL.central_mul
D 75-81 OAI.NumberTheory.ABC.Decoder.NormalForm.isH_simple
D 83-89 OAI.NumberTheory.ABC.Decoder.NormalForm.IsH.mul
D 93-95 OAI.NumberTheory.ABC.Decoder.NormalForm.lo
D 97-99 OAI.NumberTheory.ABC.Decoder.NormalForm.hi
D 102-103 OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo
D 106-107 OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi
D 109-119 OAI.NumberTheory.ABC.Decoder.NormalForm.lo_add_hi
D 121-140 OAI.NumberTheory.ABC.Decoder.NormalForm.lo_hi_add
D 146-154 OAI.NumberTheory.ABC.Decoder.NormalForm.splice
D 156-159 OAI.NumberTheory.ABC.Decoder.NormalForm.splice_eq
D 161-163 OAI.NumberTheory.ABC.Decoder.NormalForm.N
D 165-167 OAI.NumberTheory.ABC.Decoder.NormalForm.tail
D 169-171 OAI.NumberTheory.ABC.Decoder.NormalForm.entry_N
D 173-175 OAI.NumberTheory.ABC.Decoder.NormalForm.entry_tail
D 177-179 OAI.NumberTheory.ABC.Decoder.NormalForm.isL_N
D 181-183 OAI.NumberTheory.ABC.Decoder.NormalForm.isH_tail
D 185-190 OAI.NumberTheory.ABC.Decoder.NormalForm.factor
D 192-201 OAI.NumberTheory.ABC.Decoder.NormalForm.splice_mul
D 203-206 OAI.NumberTheory.ABC.Decoder.NormalForm.N_unique
D 213-217 OAI.NumberTheory.ABC.Decoder.NormalForm.map_N
D 219-220 OAI.NumberTheory.ABC.Decoder.NormalForm.IsL.N_eq_self
D 232-235 OAI.NumberTheory.ABC.Decoder.NormalForm.N_mul_right
D 237-238 OAI.NumberTheory.ABC.Decoder.NormalForm.N_mul_N
D 248-250 OAI.NumberTheory.ABC.Decoder.NormalForm.coords
D 252-255 OAI.NumberTheory.ABC.Decoder.NormalForm.cell
D 257-259 OAI.NumberTheory.ABC.Decoder.NormalForm.slot_cell
D 261-263 OAI.NumberTheory.ABC.Decoder.NormalForm.isL_cell
D 265-267 OAI.NumberTheory.ABC.Decoder.NormalForm.coords_cell
D 269-276 OAI.NumberTheory.ABC.Decoder.NormalForm.IsL.cell_coords
D 278-279 OAI.NumberTheory.ABC.Decoder.NormalForm.N_cell
D 281-283 OAI.NumberTheory.ABC.Decoder.NormalForm.cell_coords_N
D 285-286 OAI.NumberTheory.ABC.Decoder.NormalForm.map_coords
D 288-296 OAI.NumberTheory.ABC.Decoder.NormalForm.map_cell
```

### `vendor/OAI/NumberTheory/ABC/Decoder/OrbitProof.lean`

```text
D 34-37 OAI.NumberTheory.ABC.Decoder.NormalForm.liftZ
D 42-43 OAI.NumberTheory.ABC.Decoder.NormalForm.entry_liftZ
D 45-47 OAI.NumberTheory.ABC.Decoder.NormalForm.liftZ_simple
D 49-51 OAI.NumberTheory.ABC.Decoder.NormalForm.liftZ_central
D 53-57 OAI.NumberTheory.ABC.Decoder.NormalForm.map_liftZ
D 61-64 OAI.NumberTheory.ABC.Decoder.NormalForm.degree_int
D 66-70 OAI.NumberTheory.ABC.Decoder.NormalForm.hasDegree_liftZ
D 72-78 OAI.NumberTheory.ABC.Decoder.NormalForm.hasDegree_scaled
D 84-86 OAI.NumberTheory.ABC.Decoder.NormalForm.translate
D 88-89 OAI.NumberTheory.ABC.Decoder.NormalForm.point
D 91-93 OAI.NumberTheory.ABC.Decoder.NormalForm.hasDegree_translate
D 95-99 OAI.NumberTheory.ABC.Decoder.NormalForm.aeval_translate
D 101-117 OAI.NumberTheory.ABC.Decoder.NormalForm.center
D 119-137 OAI.NumberTheory.ABC.Decoder.NormalForm.tri
D 143-170 OAI.NumberTheory.ABC.Decoder.NormalForm.exists_change
D 172-209 OAI.NumberTheory.ABC.Decoder.NormalForm.line
D 213-222 OAI.NumberTheory.ABC.Decoder.orbitStatement
```

### `vendor/OAI/NumberTheory/ABC/Decoder/OrbitWeights.lean`

```text
D 31-33 OAI.NumberTheory.ABC.Decoder.NormalForm.HasDegree
D 35-38 OAI.NumberTheory.ABC.Decoder.NormalForm.IsSmall
D 42-66 OAI.NumberTheory.ABC.Decoder.NormalForm.degree_N
D 68-71 OAI.NumberTheory.ABC.Decoder.NormalForm.HasDegree.normal
D 73-77 OAI.NumberTheory.ABC.Decoder.NormalForm.IsSmall.normal
D 83-89 OAI.NumberTheory.ABC.Decoder.NormalForm.HasDegree.mul
D 91-93 OAI.NumberTheory.ABC.Decoder.NormalForm.HasDegree.onSlot
D 95-101 OAI.NumberTheory.ABC.Decoder.NormalForm.hasDegree_cell
D 103-109 OAI.NumberTheory.ABC.Decoder.NormalForm.hasDegree_simple
D 113-118 OAI.NumberTheory.ABC.Decoder.NormalForm.IsSmall.mul
D 120-122 OAI.NumberTheory.ABC.Decoder.NormalForm.IsSmall.onSlot
D 124-130 OAI.NumberTheory.ABC.Decoder.NormalForm.isSmall_cell
D 132-138 OAI.NumberTheory.ABC.Decoder.NormalForm.isSmall_simple
D 140-165 OAI.NumberTheory.ABC.Decoder.NormalForm.IsSmall.conj
```

### `vendor/OAI/NumberTheory/ABC/Decoder/Packet.lean`

```text
D 18-31 OAI.NumberTheory.ABC.Decoder.Packet OAI.NumberTheory.ABC.Decoder.Packet.B OAI.NumberTheory.ABC.Decoder.Packet.F OAI.NumberTheory.ABC.Decoder.Packet.V OAI.NumberTheory.ABC.Decoder.Packet.casesOn OAI.NumberTheory.ABC.Decoder.Packet.decB OAI.NumberTheory.ABC.Decoder.Packet.decV OAI.NumberTheory.ABC.Decoder.Packet.finB OAI.NumberTheory.ABC.Decoder.Packet.finV OAI.NumberTheory.ABC.Decoder.Packet.inhB OAI.NumberTheory.ABC.Decoder.Packet.inhV OAI.NumberTheory.ABC.Decoder.Packet.left_inv OAI.NumberTheory.ABC.Decoder.Packet.mk OAI.NumberTheory.ABC.Decoder.Packet.mk.noConfusion OAI.NumberTheory.ABC.Decoder.Packet.noConfusion OAI.NumberTheory.ABC.Decoder.Packet.rec OAI.NumberTheory.ABC.Decoder.Packet.recOn OAI.NumberTheory.ABC.Decoder.Packet.π
D 36-37 OAI.NumberTheory.ABC.Decoder.PacketSys
```

### `vendor/OAI/NumberTheory/ABC/Decoder/PacketCartier.lean`

```text
D 31-32 OAI.NumberTheory.ABC.Decoder.Cartier.top
D 34-37 OAI.NumberTheory.ABC.Decoder.Cartier.coeff_top
D 39-41 OAI.NumberTheory.ABC.Decoder.Cartier.top_add
D 43-45 OAI.NumberTheory.ABC.Decoder.Cartier.top_mul_C
D 47-57 OAI.NumberTheory.ABC.Decoder.Cartier.top_mul_X_pow
D 59-67 OAI.NumberTheory.ABC.Decoder.Cartier.top_eq_C
D 69-75 OAI.NumberTheory.ABC.Decoder.Cartier.top_taylor_small
D 77-92 OAI.NumberTheory.ABC.Decoder.Cartier.top_taylor
D 100-101 OAI.NumberTheory.ABC.Decoder.Cartier.lower
D 103-112 OAI.NumberTheory.ABC.Decoder.Cartier.natDegree_lower_le
D 116-122 OAI.NumberTheory.ABC.Decoder.Cartier.top_taylor_int
D 124-129 OAI.NumberTheory.ABC.Decoder.Cartier.eval_lower
D 131-148 OAI.NumberTheory.ABC.Decoder.Cartier.taylor_coeff_lower_mem
```

### `vendor/OAI/NumberTheory/ABC/Decoder/PacketConstruct.lean`

```text
D 30-32 OAI.NumberTheory.ABC.Decoder.Orbit.gen
D 34-36 OAI.NumberTheory.ABC.Decoder.Orbit.packetSpan
D 38-40 OAI.NumberTheory.ABC.Decoder.Orbit.finrank_packetSpan_le
D 42-45 OAI.NumberTheory.ABC.Decoder.Orbit.gen_mem
D 47-51 OAI.NumberTheory.ABC.Decoder.Orbit.packetSpan_mono
D 53-65 OAI.NumberTheory.ABC.Decoder.Orbit.frame_col_mem
D 67-74 OAI.NumberTheory.ABC.Decoder.Orbit.triangular
D 78-86 OAI.NumberTheory.ABC.Decoder.Orbit.compressed_mul_inv
D 88-116 OAI.NumberTheory.ABC.Decoder.Orbit.exists_frameData
```

### `vendor/OAI/NumberTheory/ABC/Decoder/PacketFrame.lean`

```text
D 25-29 OAI.NumberTheory.ABC.Decoder.Orbit.pointMat
D 31-34 OAI.NumberTheory.ABC.Decoder.testProj
D 37-41 OAI.NumberTheory.ABC.Decoder.testProj_apply
D 43-53 OAI.NumberTheory.ABC.Decoder.FrameData OAI.NumberTheory.ABC.Decoder.FrameData.casesOn OAI.NumberTheory.ABC.Decoder.FrameData.frame OAI.NumberTheory.ABC.Decoder.FrameData.left_inv OAI.NumberTheory.ABC.Decoder.FrameData.liftAmbient OAI.NumberTheory.ABC.Decoder.FrameData.mk OAI.NumberTheory.ABC.Decoder.FrameData.mk.noConfusion OAI.NumberTheory.ABC.Decoder.FrameData.noConfusion OAI.NumberTheory.ABC.Decoder.FrameData.nonempty OAI.NumberTheory.ABC.Decoder.FrameData.rec OAI.NumberTheory.ABC.Decoder.FrameData.recOn
D 55-62 OAI.NumberTheory.ABC.Decoder.FrameData.packet
D 64-68 OAI.NumberTheory.ABC.Decoder.FrameStatement
```

### `vendor/OAI/NumberTheory/ABC/Decoder/PacketLine.lean`

```text
D 22-48 OAI.NumberTheory.ABC.Decoder.Orbit.combine_mem
D 52-68 OAI.NumberTheory.ABC.Decoder.Orbit.change_mem
D 72-78 OAI.NumberTheory.ABC.Decoder.Orbit.Interpolates
D 80-119 OAI.NumberTheory.ABC.Decoder.Orbit.gen_interpolates
D 121-149 OAI.NumberTheory.ABC.Decoder.Orbit.packetSpan_interpolate
```

### `vendor/OAI/NumberTheory/ABC/Decoder/PacketOption.lean`

```text
D 21-29 OAI.NumberTheory.ABC.Decoder.optionEquivRight_monomial
D 31-42 OAI.NumberTheory.ABC.Decoder.optionEquivRight_coeff_coeff
D 44-53 OAI.NumberTheory.ABC.Decoder.optionEquivRight_eval_coeff
D 55-67 OAI.NumberTheory.ABC.Decoder.optionEquivRight_taylor_coeff
```

### `vendor/OAI/NumberTheory/ABC/Decoder/PacketRealize.lean`

```text
D 32-54 OAI.NumberTheory.ABC.Decoder.frame_realize
```

### `vendor/OAI/NumberTheory/ABC/Decoder/PacketStrong.lean`

```text
D 25-39 OAI.NumberTheory.ABC.Decoder.Packet.Strong OAI.NumberTheory.ABC.Decoder.Packet.Strong.casesOn OAI.NumberTheory.ABC.Decoder.Packet.Strong.dim OAI.NumberTheory.ABC.Decoder.Packet.Strong.line OAI.NumberTheory.ABC.Decoder.Packet.Strong.mk OAI.NumberTheory.ABC.Decoder.Packet.Strong.pop OAI.NumberTheory.ABC.Decoder.Packet.Strong.rec OAI.NumberTheory.ABC.Decoder.Packet.Strong.recOn
D 41-43 OAI.NumberTheory.ABC.Decoder.PacketSys.Strong
```

### `vendor/OAI/NumberTheory/ABC/Decoder/Parameter.lean`

```text
D 27-33 OAI.NumberTheory.ABC.Decoder.weight_option
D 37-46 OAI.NumberTheory.ABC.Decoder.option_degree_le
D 48-51 OAI.NumberTheory.ABC.Decoder.option_degree_coarse
D 53-60 OAI.NumberTheory.ABC.Decoder.option_leading
D 62-75 OAI.NumberTheory.ABC.Decoder.option_tri
```

### `vendor/OAI/NumberTheory/ABC/Decoder/Ratio.lean`

```text
D 26-57 OAI.NumberTheory.ABC.Decoder.subdivide
D 60-79 OAI.NumberTheory.ABC.Decoder.count_ratio
```

### `vendor/OAI/NumberTheory/ABC/Decoder/Robust.lean`

```text
D 30-33 OAI.NumberTheory.ABC.Decoder.transfer_C
D 35-37 OAI.NumberTheory.ABC.Decoder.transfer_mul_C
D 39-43 OAI.NumberTheory.ABC.Decoder.transfer_entry
D 45-52 OAI.NumberTheory.ABC.Decoder.deg_entry
D 54-59 OAI.NumberTheory.ABC.Decoder.sub_probe
E 68-68 OAI.NumberTheory.ABC.Decoder._aux_OAI_NumberTheory_ABC_Decoder_Robust___macroRules__private_OAI_NumberTheory_ABC_Decoder_Robust_0_OAI_NumberTheory_ABC_Decoder_termOut_1 OAI.NumberTheory.ABC.Decoder._aux_OAI_NumberTheory_ABC_Decoder_Robust___unexpand_MvPolynomial_1 OAI.NumberTheory.ABC.Decoder.termOut
D 70-74 OAI.NumberTheory.ABC.Decoder.Reads
D 76-78 OAI.NumberTheory.ABC.Decoder.centers
D 80-100 OAI.NumberTheory.ABC.Decoder.reads_certificate
D 104-121 OAI.NumberTheory.ABC.Decoder.hasDecode_frame
D 123-128 OAI.NumberTheory.ABC.Decoder.FrameData.robust
D 130-139 OAI.NumberTheory.ABC.Decoder.spec_of_orbit_frame
```

### `vendor/OAI/NumberTheory/ABC/Decoder/Root.lean`

```text
E 19-19 OAI.NumberTheory.ABC.Decoder.Root.simple_i
E 21-21 OAI.NumberTheory.ABC.Decoder.Root.simple_j
D 23-24 OAI.NumberTheory.ABC.Decoder.Root.step_simple
E 26-26 OAI.NumberTheory.ABC.Decoder.Root.top_i
E 28-28 OAI.NumberTheory.ABC.Decoder.Root.top_j
D 30-31 OAI.NumberTheory.ABC.Decoder.Root.step_top
D 33-33 OAI.NumberTheory.ABC.Decoder.Root.step_pos
D 35-36 OAI.NumberTheory.ABC.Decoder.Root.step_le
D 38-45 OAI.NumberTheory.ABC.Decoder.Root.card_le
D 47-48 OAI.NumberTheory.ABC.Decoder.Root.Mid
D 50-50 OAI.NumberTheory.ABC.Decoder.Root.left
D 52-52 OAI.NumberTheory.ABC.Decoder.Root.right
E 57-57 OAI.NumberTheory.ABC.Decoder.Root.left_i
E 59-59 OAI.NumberTheory.ABC.Decoder.Root.left_j
E 61-61 OAI.NumberTheory.ABC.Decoder.Root.right_i
E 63-63 OAI.NumberTheory.ABC.Decoder.Root.right_j
D 65-69 OAI.NumberTheory.ABC.Decoder.Root.step_add
D 71-74 OAI.NumberTheory.ABC.Decoder.Root.step_left_lt
D 76-79 OAI.NumberTheory.ABC.Decoder.Root.step_right_lt
```

### `vendor/OAI/NumberTheory/ABC/Decoder/Slot.lean`

```text
D 29-35 OAI.NumberTheory.ABC.Decoder.Slot.card_le
D 37-37 OAI.NumberTheory.ABC.Decoder.smallWt_nonneg
D 39-40 OAI.NumberTheory.ABC.Decoder.smallWt_le_carnot
D 42-43 OAI.NumberTheory.ABC.Decoder.carnot_le
D 45-47 OAI.NumberTheory.ABC.Decoder.weight_smallWt_le
D 49-52 OAI.NumberTheory.ABC.Decoder.weight_carnot_le
D 56-63 OAI.NumberTheory.ABC.Decoder.Aperture.carnot_le
D 65-71 OAI.NumberTheory.ABC.Decoder.Aperture.embed
D 76-77 OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient
D 79-80 OAI.NumberTheory.ABC.Decoder.Aperture.nonempty
D 84-85 OAI.NumberTheory.ABC.Decoder.one_le_smallWt
D 87-89 OAI.NumberTheory.ABC.Decoder.smallWt_le
D 91-92 OAI.NumberTheory.ABC.Decoder.one_le_carnot
D 94-104 OAI.NumberTheory.ABC.Decoder.degreeBox
D 106-107 OAI.NumberTheory.ABC.Decoder.instFintypeAmbient
D 109-110 OAI.NumberTheory.ABC.Decoder.instFintypeAperture
D 112-119 OAI.NumberTheory.ABC.Decoder.Ambient.card_le
```

### `vendor/OAI/NumberTheory/ABC/Decoder/SlotDefs.lean`

```text
D 21-26 OAI.NumberTheory.ABC.Decoder.Slot OAI.NumberTheory.ABC.Decoder.Slot.casesOn OAI.NumberTheory.ABC.Decoder.Slot.ext OAI.NumberTheory.ABC.Decoder.Slot.ext_iff OAI.NumberTheory.ABC.Decoder.Slot.idx OAI.NumberTheory.ABC.Decoder.Slot.lt OAI.NumberTheory.ABC.Decoder.Slot.mk OAI.NumberTheory.ABC.Decoder.Slot.mk.noConfusion OAI.NumberTheory.ABC.Decoder.Slot.noConfusion OAI.NumberTheory.ABC.Decoder.Slot.rec OAI.NumberTheory.ABC.Decoder.Slot.recOn OAI.NumberTheory.ABC.Decoder.Slot.root OAI.NumberTheory.ABC.Decoder.instDecidableEqSlot OAI.NumberTheory.ABC.Decoder.instDecidableEqSlot.decEq
D 28-29 OAI.NumberTheory.ABC.Decoder.instFintypeSlot
D 31-33 OAI.NumberTheory.ABC.Decoder.Slot.central
D 35-37 OAI.NumberTheory.ABC.Decoder.smallWt
D 39-41 OAI.NumberTheory.ABC.Decoder.carnot
D 43-45 OAI.NumberTheory.ABC.Decoder.Ambient
D 47-49 OAI.NumberTheory.ABC.Decoder.Aperture
```

### `vendor/OAI/NumberTheory/ABC/Decoder/Spec.lean`

```text
D 25-40 OAI.NumberTheory.ABC.Decoder.Packet.Robust
D 42-47 OAI.NumberTheory.ABC.Decoder.Spec
```

### `vendor/OAI/NumberTheory/ABC/Decoder/Transfer.lean`

```text
E 28-28 OAI.NumberTheory.ABC.Decoder._aux_OAI_NumberTheory_ABC_Decoder_Transfer___macroRules__private_OAI_NumberTheory_ABC_Decoder_Transfer_0_OAI_NumberTheory_ABC_Decoder_termOut_1 OAI.NumberTheory.ABC.Decoder._aux_OAI_NumberTheory_ABC_Decoder_Transfer___unexpand_MvPolynomial_1 OAI.NumberTheory.ABC.Decoder.termOut
E 29-29 OAI.NumberTheory.ABC.Decoder._aux_OAI_NumberTheory_ABC_Decoder_Transfer___macroRules__private_OAI_NumberTheory_ABC_Decoder_Transfer_0_OAI_NumberTheory_ABC_Decoder_termWC_1 OAI.NumberTheory.ABC.Decoder._aux_OAI_NumberTheory_ABC_Decoder_Transfer___unexpand_OAI_NumberTheory_ABC_Witt_W_1 OAI.NumberTheory.ABC.Decoder.termWC
D 31-32 OAI.NumberTheory.ABC.Decoder.combine
D 34-49 OAI.NumberTheory.ABC.Decoder.combine_deg
D 51-56 OAI.NumberTheory.ABC.Decoder.combine_subst
D 60-80 OAI.NumberTheory.ABC.Decoder.combine_high
D 84-104 OAI.NumberTheory.ABC.Decoder.exists_transfer
```

### `vendor/OAI/NumberTheory/ABC/FiniteObstruction.lean`

```text
D 15-17 OAI.NumberTheory.ABC.finite_obstruction
```

### `vendor/OAI/NumberTheory/ABC/HeightBounds.lean`

```text
D 18-22 OAI.NumberTheory.ABC.abvMax_pair
D 24-27 OAI.NumberTheory.ABC.hasMean_projectiveHeight
D 29-31 OAI.NumberTheory.ABC.projectiveHeight_pair
D 33-37 OAI.NumberTheory.ABC.hasMean_height_div
D 39-44 OAI.NumberTheory.ABC.abv_le_height
```

### `vendor/OAI/NumberTheory/ABC/HeightPrice/Close.lean`

```text
D 29-38 OAI.NumberTheory.ABC.HeightPrice.arch_restrict
D 40-51 OAI.NumberTheory.ABC.HeightPrice.pf_restrict
D 54-73 OAI.NumberTheory.ABC.HeightPrice.exists_price
```

### `vendor/OAI/NumberTheory/ABC/HeightPrice/Glue.lean`

```text
D 16-24 OAI.NumberTheory.ABC.HeightPrice.approx_inf
D 28-49 OAI.NumberTheory.ABC.HeightPrice.glue_inf
D 54-61 OAI.NumberTheory.ABC.HeightPrice.combination
D 63-65 OAI.NumberTheory.ABC.HeightPrice.overhead
D 67-86 OAI.NumberTheory.ABC.HeightPrice.patch
```

### `vendor/OAI/NumberTheory/ABC/HeightPrice/Height.lean`

```text
D 29-32 OAI.NumberTheory.ABC.HeightPrice.blend_mean
D 35-51 OAI.NumberTheory.ABC.HeightPrice.exists_bound
D 53-94 OAI.NumberTheory.ABC.HeightPrice.height
```

### `vendor/OAI/NumberTheory/ABC/HeightPrice/Menu.lean`

```text
D 30-52 OAI.NumberTheory.ABC.HeightPrice.bound_entries
D 54-84 OAI.NumberTheory.ABC.HeightPrice.gap_test
D 86-106 OAI.NumberTheory.ABC.HeightPrice.menu
```

### `vendor/OAI/NumberTheory/ABC/HeightPrice/Offers.lean`

```text
D 19-22 OAI.NumberTheory.ABC.HeightPrice.Bound
D 26-30 OAI.NumberTheory.ABC.HeightPrice.Bound.mono
D 32-33 OAI.NumberTheory.ABC.HeightPrice.ga_inf
D 35-36 OAI.NumberTheory.ABC.HeightPrice.ga_fin
D 38-39 OAI.NumberTheory.ABC.HeightPrice.Bound.neg
D 43-56 OAI.NumberTheory.ABC.HeightPrice.Bound.add
D 58-67 OAI.NumberTheory.ABC.HeightPrice.Bound.smul
D 69-81 OAI.NumberTheory.ABC.HeightPrice.Bound.pow
D 84-90 OAI.NumberTheory.ABC.HeightPrice.bound_inf
D 98-99 OAI.NumberTheory.ABC.HeightPrice.toll_nonneg
D 101-103 OAI.NumberTheory.ABC.HeightPrice.fee_smul
D 105-109 OAI.NumberTheory.ABC.HeightPrice.fee_smul_le
D 111-115 OAI.NumberTheory.ABC.HeightPrice.fee_sub
D 117-119 OAI.NumberTheory.ABC.HeightPrice.fee_pow
D 123-126 OAI.NumberTheory.ABC.HeightPrice.cut
D 129-141 OAI.NumberTheory.ABC.HeightPrice.cut_fee
D 143-146 OAI.NumberTheory.ABC.HeightPrice.blend
D 148-168 OAI.NumberTheory.ABC.HeightPrice.cut_bound
D 171-182 OAI.NumberTheory.ABC.HeightPrice.fee_lower
```

### `vendor/OAI/NumberTheory/ABC/HeightPrice/Patched.lean`

```text
D 18-27 OAI.NumberTheory.ABC.HeightPrice.Patched OAI.NumberTheory.ABC.HeightPrice.Patched.acheap OAI.NumberTheory.ABC.HeightPrice.Patched.casesOn OAI.NumberTheory.ABC.HeightPrice.Patched.fcheap OAI.NumberTheory.ABC.HeightPrice.Patched.fee OAI.NumberTheory.ABC.HeightPrice.Patched.fin OAI.NumberTheory.ABC.HeightPrice.Patched.inf OAI.NumberTheory.ABC.HeightPrice.Patched.mk OAI.NumberTheory.ABC.HeightPrice.Patched.rec OAI.NumberTheory.ABC.HeightPrice.Patched.recOn
D 32-42 OAI.NumberTheory.ABC.HeightPrice.Patched.amplify
D 44-88 OAI.NumberTheory.ABC.HeightPrice.Patched.endgame
D 93-98 OAI.NumberTheory.ABC.HeightPrice.small
D 100-102 OAI.NumberTheory.ABC.HeightPrice.large
D 104-120 OAI.NumberTheory.ABC.HeightPrice.Patched.obstruction
```

### `vendor/OAI/NumberTheory/ABC/HeightPrice/Spec.lean`

```text
D 21-33 OAI.NumberTheory.ABC.HeightPrice.Menu
D 35-38 OAI.NumberTheory.ABC.HeightPrice.HasPrice
```

### `vendor/OAI/NumberTheory/ABC/Homogeneous.lean`

```text
D 18-44 OAI.NumberTheory.ABC.Homogeneous.induction_on_C_add_X
D 46-48 OAI.NumberTheory.ABC.Homogeneous.smul
D 50-58 OAI.NumberTheory.ABC.Homogeneous.aeval
D 66-71 OAI.NumberTheory.ABC.Homogeneous.rename
D 79-88 OAI.NumberTheory.ABC.Homogeneous.reweight
D 95-98 OAI.NumberTheory.ABC.Homogeneous.sub
```

### `vendor/OAI/NumberTheory/ABC/Obstruction.lean`

```text
D 32-42 OAI.NumberTheory.ABC.Seed.Certified
D 44-54 OAI.NumberTheory.ABC.Seed.GivesProbes
D 56-59 OAI.NumberTheory.ABC.FiniteObstruction
```

### `vendor/OAI/NumberTheory/ABC/Polar.lean`

```text
D 21-54 OAI.NumberTheory.ABC.Polar.polar
```

### `vendor/OAI/NumberTheory/ABC/Polar/DualAction.lean`

```text
D 31-33 OAI.NumberTheory.ABC.Polar.Action
D 40-48 OAI.NumberTheory.ABC.Polar.Action.exists_of_commute
D 52-53 OAI.NumberTheory.ABC.Polar.Action.C_apply
D 55-57 OAI.NumberTheory.ABC.Polar.Action.pair
D 59-59 OAI.NumberTheory.ABC.Polar.Action.pair_apply
D 61-62 OAI.NumberTheory.ABC.Polar.Action.pair_mul
D 64-65 OAI.NumberTheory.ABC.Polar.Action.pair_one
D 67-69 OAI.NumberTheory.ABC.Polar.Action.Lowers
D 74-86 OAI.NumberTheory.ABC.Polar.Action.Lowers.homog
D 88-94 OAI.NumberTheory.ABC.Polar.Action.Lowers.graded
D 96-103 OAI.NumberTheory.ABC.Polar.Action.Lowers.deg
D 108-119 OAI.NumberTheory.ABC.Polar.weight_induction
D 123-125 OAI.NumberTheory.ABC.Polar.through
D 127-151 OAI.NumberTheory.ABC.Polar.Action.Lowers.perfect
D 155-167 OAI.NumberTheory.ABC.Polar.intertwine
D 169-172 OAI.NumberTheory.ABC.Polar.Action.commutes_with
D 176-192 OAI.NumberTheory.ABC.Polar.GradedPair.apply_response_all
D 194-202 OAI.NumberTheory.ABC.Polar.PerfectOn.ext_monomial
D 204-209 OAI.NumberTheory.ABC.Polar.GradedPair.zero_of_deg_lt
D 211-213 OAI.NumberTheory.ABC.Polar.Action.Lowers.deg'
```

### `vendor/OAI/NumberTheory/ABC/Polar/DualPairing.lean`

```text
D 23-25 OAI.NumberTheory.ABC.Polar.PerfectOn
D 31-32 OAI.NumberTheory.ABC.Polar.PerfectOn.flip
D 34-43 OAI.NumberTheory.ABC.Polar.PerfectOn.of_right
D 45-51 OAI.NumberTheory.ABC.Polar.PerfectOn.ext_right
D 53-57 OAI.NumberTheory.ABC.Polar.PerfectOn.response
D 59-60 OAI.NumberTheory.ABC.Polar.PerfectOn.mem_response
D 62-66 OAI.NumberTheory.ABC.Polar.PerfectOn.apply_response
D 70-76 OAI.NumberTheory.ABC.Polar.detect_monomial
D 81-85 OAI.NumberTheory.ABC.Polar.GradedPair
D 91-91 OAI.NumberTheory.ABC.Polar.GradedPair.flip
D 93-97 OAI.NumberTheory.ABC.Polar.GradedPair.detect_overlap
D 99-127 OAI.NumberTheory.ABC.Polar.GradedPair.detect_support
```

### `vendor/OAI/NumberTheory/ABC/Polar/DualPrimitives.lean`

```text
D 25-56 OAI.NumberTheory.ABC.Polar.single_of_eval_add
```

### `vendor/OAI/NumberTheory/ABC/Polar/DualPull.lean`

```text
D 22-26 OAI.NumberTheory.ABC.Polar.encode
D 30-30 OAI.NumberTheory.ABC.Polar.encode_apply
D 32-33 OAI.NumberTheory.ABC.Polar.map_encode
D 36-38 OAI.NumberTheory.ABC.Polar.pull
D 40-44 OAI.NumberTheory.ABC.Polar.waeval_pull
D 48-49 OAI.NumberTheory.ABC.Polar.constantCoeff_pull
D 51-69 OAI.NumberTheory.ABC.Polar.invDeriv_pull
D 71-76 OAI.NumberTheory.ABC.Polar.homog_encode
D 80-82 OAI.NumberTheory.ABC.Polar.pull_homog
D 84-86 OAI.NumberTheory.ABC.Polar.pull_deg
```

### `vendor/OAI/NumberTheory/ABC/Polar/DualPush.lean`

```text
D 29-31 OAI.NumberTheory.ABC.Polar.additive
D 33-40 OAI.NumberTheory.ABC.Polar.tests_injective
D 42-46 OAI.NumberTheory.ABC.Polar.coeff_tests_additive
D 48-57 OAI.NumberTheory.ABC.Polar.pair_unit
D 61-69 OAI.NumberTheory.ABC.Polar.wlower_X_additive
D 71-84 OAI.NumberTheory.ABC.Polar.pair_additive
D 89-95 OAI.NumberTheory.ABC.Polar.pull_additive
D 101-105 OAI.NumberTheory.ABC.Polar.image
D 107-111 OAI.NumberTheory.ABC.Polar.pair_image
D 113-124 OAI.NumberTheory.ABC.Polar.image_homog
D 126-132 OAI.NumberTheory.ABC.Polar.image_coeff
D 134-146 OAI.NumberTheory.ABC.Polar.chain_image
D 148-154 OAI.NumberTheory.ABC.Polar.chain_poly
D 156-159 OAI.NumberTheory.ABC.Polar.pair_pull
```

### `vendor/OAI/NumberTheory/ABC/Polar/DualTransfer.lean`

```text
D 25-29 OAI.NumberTheory.ABC.Polar.weight_wt
D 31-33 OAI.NumberTheory.ABC.Polar.homog_wt_iff
D 37-39 OAI.NumberTheory.ABC.Polar.image_isWeightedHomogeneous
D 47-50 OAI.NumberTheory.ABC.Polar.transfer
D 52-53 OAI.NumberTheory.ABC.Polar.transfer_deg
D 55-57 OAI.NumberTheory.ABC.Polar.pair_transfer
D 59-62 OAI.NumberTheory.ABC.Polar.ret_monomial_homog
D 64-72 OAI.NumberTheory.ABC.Polar.support_transfer
D 74-86 OAI.NumberTheory.ABC.Polar.transfer_one
D 88-110 OAI.NumberTheory.ABC.Polar.transfer_axis
D 114-133 OAI.NumberTheory.ABC.Polar.pull_wlower_transfer
D 139-148 OAI.NumberTheory.ABC.Polar.shift_transfer
D 150-157 OAI.NumberTheory.ABC.Polar.jet_transfer
```

### `vendor/OAI/NumberTheory/ABC/Polar/DualWittAction.lean`

```text
D 37-39 OAI.NumberTheory.ABC.Polar.tests
D 41-42 OAI.NumberTheory.ABC.Polar.tests_ne_zero
D 46-72 OAI.NumberTheory.ABC.Polar.additive_monomials
D 75-93 OAI.NumberTheory.ABC.Polar.additive_of_invDeriv_constant
D 97-100 OAI.NumberTheory.ABC.Polar.exists_wlower
D 103-104 OAI.NumberTheory.ABC.Polar.wlower
D 107-109 OAI.NumberTheory.ABC.Polar.wlower_X
D 111-114 OAI.NumberTheory.ABC.Polar.shift_wlower
D 117-120 OAI.NumberTheory.ABC.Polar.invDeriv_wlower
D 123-125 OAI.NumberTheory.ABC.Polar.coeff_wlower
D 130-136 OAI.NumberTheory.ABC.Polar.slot_weight_ge_one
D 139-140 OAI.NumberTheory.ABC.Polar.wt_tests
D 144-149 OAI.NumberTheory.ABC.Polar.wlower_scaled
D 151-155 OAI.NumberTheory.ABC.Polar.wlower_lowers
D 159-188 OAI.NumberTheory.ABC.Polar.wlower_kernel
D 190-194 OAI.NumberTheory.ABC.Polar.wlower_perfect
```

### `vendor/OAI/NumberTheory/ABC/Polar/Linear.lean`

```text
D 21-27 OAI.NumberTheory.ABC.Polar.polar_aux
D 29-33 OAI.NumberTheory.ABC.Polar.mixed
D 37-41 OAI.NumberTheory.ABC.Polar.orthogonal
D 43-52 OAI.NumberTheory.ABC.Polar.inverse
D 56-81 OAI.NumberTheory.ABC.Polar.lineRetraction
```

### `vendor/OAI/NumberTheory/ABC/Polar/LinearCube.lean`

```text
D 24-26 OAI.NumberTheory.ABC.Polar.Cube.Pure
D 30-34 OAI.NumberTheory.ABC.Polar.Cube.lower
D 36-40 OAI.NumberTheory.ABC.Polar.Cube.raise
E 42-44 OAI.NumberTheory.ABC.Polar.Cube.lower_apply
E 46-48 OAI.NumberTheory.ABC.Polar.Cube.raise_apply
D 50-56 OAI.NumberTheory.ABC.Polar.Cube.lower_comm
D 58-63 OAI.NumberTheory.ABC.Polar.Cube.lower_raise_comm
D 65-70 OAI.NumberTheory.ABC.Polar.Cube.commutator
D 74-78 OAI.NumberTheory.ABC.Polar.Cube.down
D 80-84 OAI.NumberTheory.ABC.Polar.Cube.up
E 88-89 OAI.NumberTheory.ABC.Polar.Cube.down_apply
E 91-92 OAI.NumberTheory.ABC.Polar.Cube.up_apply
D 94-96 OAI.NumberTheory.ABC.Polar.Cube.down_apply_apply
D 98-100 OAI.NumberTheory.ABC.Polar.Cube.up_apply_apply
D 102-105 OAI.NumberTheory.ABC.Polar.Cube.map_down
D 107-110 OAI.NumberTheory.ABC.Polar.Cube.map_up
D 112-120 OAI.NumberTheory.ABC.Polar.Cube.down_congr
D 122-125 OAI.NumberTheory.ABC.Polar.Cube.down_zero
D 127-129 OAI.NumberTheory.ABC.Polar.Cube.pure_down
D 131-140 OAI.NumberTheory.ABC.Polar.Cube.pure_up
D 142-147 OAI.NumberTheory.ABC.Polar.Cube.down_comm
D 149-156 OAI.NumberTheory.ABC.Polar.Cube.down_raise
D 158-164 OAI.NumberTheory.ABC.Polar.Cube.down_up
```

### `vendor/OAI/NumberTheory/ABC/Polar/LinearFold.lean`

```text
D 18-26 OAI.NumberTheory.ABC.Polar.sum_pow_mem
D 28-38 OAI.NumberTheory.ABC.Polar.annihilator
D 44-71 OAI.NumberTheory.ABC.Polar.foldRetraction
```

### `vendor/OAI/NumberTheory/ABC/Polar/LinearLaplacian.lean`

```text
D 26-36 OAI.NumberTheory.ABC.Polar.Cube.raise_adjoint
D 40-43 OAI.NumberTheory.ABC.Polar.Cube.up_adjoint
D 47-49 OAI.NumberTheory.ABC.Polar.Cube.Q
D 51-51 OAI.NumberTheory.ABC.Polar.Cube.Q_zero
D 53-72 OAI.NumberTheory.ABC.Polar.Cube.sum_Q
D 74-85 OAI.NumberTheory.ABC.Polar.Cube.laplacian
D 87-118 OAI.NumberTheory.ABC.Polar.Cube.Q_pos
D 120-143 OAI.NumberTheory.ABC.Polar.Cube.harmonic
```

### `vendor/OAI/NumberTheory/ABC/Polar/LinearPotential.lean`

```text
D 27-44 OAI.NumberTheory.ABC.Polar.Cube.closed
D 48-51 OAI.NumberTheory.ABC.Polar.Cube.divergence
D 53-58 OAI.NumberTheory.ABC.Polar.Cube.pure_divergence
D 60-63 OAI.NumberTheory.ABC.Polar.Cube.map_divergence
D 65-68 OAI.NumberTheory.ABC.Polar.Cube.lap
D 72-74 OAI.NumberTheory.ABC.Polar.Cube.closed_lap
D 78-104 OAI.NumberTheory.ABC.Polar.Cube.injective_lap
D 106-120 OAI.NumberTheory.ABC.Polar.Cube.potential
```

### `vendor/OAI/NumberTheory/ABC/Polar/LinearRecurrence.lean`

```text
D 23-27 OAI.NumberTheory.ABC.Polar.Cube.Solves OAI.NumberTheory.ABC.Polar.Cube.Solves.casesOn OAI.NumberTheory.ABC.Polar.Cube.Solves.equation OAI.NumberTheory.ABC.Polar.Cube.Solves.homog OAI.NumberTheory.ABC.Polar.Cube.Solves.mk OAI.NumberTheory.ABC.Polar.Cube.Solves.rec OAI.NumberTheory.ABC.Polar.Cube.Solves.recOn
D 31-65 OAI.NumberTheory.ABC.Polar.Cube.nextLayer
D 67-98 OAI.NumberTheory.ABC.Polar.Cube.recurrence_rat
```

### `vendor/OAI/NumberTheory/ABC/Polar/LinearReduction.lean`

```text
D 27-33 OAI.NumberTheory.ABC.Polar.Cube.Solves.scale
D 35-39 OAI.NumberTheory.ABC.Polar.Cube.Solves.reduce
D 41-47 OAI.NumberTheory.ABC.Polar.Cube.Solves.reflect
D 53-65 OAI.NumberTheory.ABC.Polar.Cube.clear
D 69-95 OAI.NumberTheory.ABC.Polar.Cube.recurrence_mod
```

### `vendor/OAI/NumberTheory/ABC/Polar/LinearSquare.lean`

```text
D 21-23 OAI.NumberTheory.ABC.Polar.Cube.val
D 25-27 OAI.NumberTheory.ABC.Polar.Cube.extend
D 33-37 OAI.NumberTheory.ABC.Polar.Cube.extend_monomial
D 39-41 OAI.NumberTheory.ABC.Polar.Cube.extend_one
D 43-53 OAI.NumberTheory.ABC.Polar.Cube.extend_kill
D 57-72 OAI.NumberTheory.ABC.Polar.Cube.val_succ
D 77-83 OAI.NumberTheory.ABC.Polar.Cube.card_eq
D 87-101 OAI.NumberTheory.ABC.Polar.Cube.extend_homog
D 103-111 OAI.NumberTheory.ABC.Polar.Cube.val_equation
D 113-128 OAI.NumberTheory.ABC.Polar.Cube.extend_intertwines
D 130-137 OAI.NumberTheory.ABC.Polar.Cube.square
```

### `vendor/OAI/NumberTheory/ABC/Polar/LinearStatement.lean`

```text
D 18-27 OAI.NumberTheory.ABC.Polar.LineRetractionStatement
```

### `vendor/OAI/NumberTheory/ABC/Polar/Moments.lean`

```text
D 17-22 OAI.NumberTheory.ABC.Polar.Moments OAI.NumberTheory.ABC.Polar.Moments.casesOn OAI.NumberTheory.ABC.Polar.Moments.fourth OAI.NumberTheory.ABC.Polar.Moments.mk OAI.NumberTheory.ABC.Polar.Moments.rec OAI.NumberTheory.ABC.Polar.Moments.recOn OAI.NumberTheory.ABC.Polar.Moments.second
D 24-28 OAI.NumberTheory.ABC.Polar.SignsStatement
```

### `vendor/OAI/NumberTheory/ABC/Polar/Repeat.lean`

```text
D 18-24 OAI.NumberTheory.ABC.Polar.Moments.reindex
D 26-36 OAI.NumberTheory.ABC.Polar.Moments.replicate
```

### `vendor/OAI/NumberTheory/ABC/Polar/Retraction.lean`

```text
D 23-40 OAI.NumberTheory.ABC.Polar.Retraction OAI.NumberTheory.ABC.Polar.Retraction.L OAI.NumberTheory.ABC.Polar.Retraction.casesOn OAI.NumberTheory.ABC.Polar.Retraction.homog OAI.NumberTheory.ABC.Polar.Retraction.intertwines OAI.NumberTheory.ABC.Polar.Retraction.kill OAI.NumberTheory.ABC.Polar.Retraction.mk OAI.NumberTheory.ABC.Polar.Retraction.mk.noConfusion OAI.NumberTheory.ABC.Polar.Retraction.noConfusion OAI.NumberTheory.ABC.Polar.Retraction.one OAI.NumberTheory.ABC.Polar.Retraction.rec OAI.NumberTheory.ABC.Polar.Retraction.recOn
D 42-45 OAI.NumberTheory.ABC.Polar.linForm
D 47-50 OAI.NumberTheory.ABC.Polar.LineRetraction
D 52-53 OAI.NumberTheory.ABC.Polar.genWeight
D 55-57 OAI.NumberTheory.ABC.Polar.genCap
D 59-62 OAI.NumberTheory.ABC.Polar.TriRetraction
D 64-82 OAI.NumberTheory.ABC.Polar.TriRetractionStatement
```

### `vendor/OAI/NumberTheory/ABC/Polar/RetractionAPI.lean`

```text
D 25-37 OAI.NumberTheory.ABC.Polar.Retraction.aeval_mul
D 39-48 OAI.NumberTheory.ABC.Polar.Retraction.kill_support
D 52-71 OAI.NumberTheory.ABC.Polar.TriRetraction.kill_channel
```

### `vendor/OAI/NumberTheory/ABC/Polar/RetractionDigit.lean`

```text
D 28-29 OAI.NumberTheory.ABC.Polar.Digit.lo
D 31-32 OAI.NumberTheory.ABC.Polar.Digit.hi
D 34-37 OAI.NumberTheory.ABC.Polar.Digit.split
D 42-45 OAI.NumberTheory.ABC.Polar.Digit.splice
D 49-58 OAI.NumberTheory.ABC.Polar.Digit.splice_monomial_one
D 60-67 OAI.NumberTheory.ABC.Polar.Digit.splice_monomial
D 69-77 OAI.NumberTheory.ABC.Polar.Digit.splice_mul_expand
D 79-83 OAI.NumberTheory.ABC.Polar.Digit.splice_one
D 85-87 OAI.NumberTheory.ABC.Polar.Digit.monomial_split
D 89-98 OAI.NumberTheory.ABC.Polar.Digit.splice_kill
D 102-110 OAI.NumberTheory.ABC.Polar.Digit.expand_homog
D 112-123 OAI.NumberTheory.ABC.Polar.Digit.splice_homog
D 125-143 OAI.NumberTheory.ABC.Polar.Digit.low_carry
D 145-175 OAI.NumberTheory.ABC.Polar.Digit.splice_X_mul
```

### `vendor/OAI/NumberTheory/ABC/Polar/RetractionDilate.lean`

```text
D 32-34 OAI.NumberTheory.ABC.Polar.linForm_homog
D 41-42 OAI.NumberTheory.ABC.Polar.Split.π
D 44-44 OAI.NumberTheory.ABC.Polar.Split.π_inr
D 46-48 OAI.NumberTheory.ABC.Polar.Split.π_inl
D 50-56 OAI.NumberTheory.ABC.Polar.Split.π_homog
D 58-59 OAI.NumberTheory.ABC.Polar.Split.error
D 61-61 OAI.NumberTheory.ABC.Polar.Split.π_error
D 65-66 OAI.NumberTheory.ABC.Polar.Split.ψ
D 68-75 OAI.NumberTheory.ABC.Polar.Split.ψ_homog
D 77-78 OAI.NumberTheory.ABC.Polar.Split.ψ_X
D 80-86 OAI.NumberTheory.ABC.Polar.Split.π_ψ
D 88-98 OAI.NumberTheory.ABC.Polar.Split.ψ_form
D 106-109 OAI.NumberTheory.ABC.Polar.expand_eq
D 111-151 OAI.NumberTheory.ABC.Polar.LineRetraction.dilate
```

### `vendor/OAI/NumberTheory/ABC/Polar/RetractionExtend.lean`

```text
E 24-24 OAI.NumberTheory.ABC.Polar.OpExtension._aux_OAI_NumberTheory_ABC_Polar_RetractionExtend___macroRules__private_OAI_NumberTheory_ABC_Polar_RetractionExtend_0_OAI_NumberTheory_ABC_Polar_OpExtension_termS_1 OAI.NumberTheory.ABC.Polar.OpExtension._aux_OAI_NumberTheory_ABC_Polar_RetractionExtend___unexpand_MvPolynomial_1 OAI.NumberTheory.ABC.Polar.OpExtension.termS
E 25-25 OAI.NumberTheory.ABC.Polar.OpExtension._aux_OAI_NumberTheory_ABC_Polar_RetractionExtend___macroRules__private_OAI_NumberTheory_ABC_Polar_RetractionExtend_0_OAI_NumberTheory_ABC_Polar_OpExtension_termR_1 OAI.NumberTheory.ABC.Polar.OpExtension._aux_OAI_NumberTheory_ABC_Polar_RetractionExtend___unexpand_MvPolynomial_2 OAI.NumberTheory.ABC.Polar.OpExtension.termR
D 31-33 OAI.NumberTheory.ABC.Polar.OpExtension.separate
D 35-40 OAI.NumberTheory.ABC.Polar.OpExtension.separate_rename
D 42-52 OAI.NumberTheory.ABC.Polar.OpExtension.separate_outside
D 54-56 OAI.NumberTheory.ABC.Polar.OpExtension.extend
D 58-64 OAI.NumberTheory.ABC.Polar.OpExtension.extend_rename_mul
D 66-68 OAI.NumberTheory.ABC.Polar.OpExtension.extend_one
D 70-78 OAI.NumberTheory.ABC.Polar.OpExtension.extend_mul_outside
D 80-90 OAI.NumberTheory.ABC.Polar.OpExtension.extend_kill
D 94-133 OAI.NumberTheory.ABC.Polar.OpExtension.separate_induction
D 135-146 OAI.NumberTheory.ABC.Polar.OpExtension.extend_homog
D 148-161 OAI.NumberTheory.ABC.Polar.OpExtension.extend_intertwines
```

### `vendor/OAI/NumberTheory/ABC/Polar/RetractionSlot.lean`

```text
D 33-55 OAI.NumberTheory.ABC.Polar.supported_of_high_vars
D 59-63 OAI.NumberTheory.ABC.Polar.coeff_insert
D 65-79 OAI.NumberTheory.ABC.Polar.SlotOp OAI.NumberTheory.ABC.Polar.SlotOp.F OAI.NumberTheory.ABC.Polar.SlotOp.casesOn OAI.NumberTheory.ABC.Polar.SlotOp.homog OAI.NumberTheory.ABC.Polar.SlotOp.intertwines OAI.NumberTheory.ABC.Polar.SlotOp.kill OAI.NumberTheory.ABC.Polar.SlotOp.mk OAI.NumberTheory.ABC.Polar.SlotOp.mk.noConfusion OAI.NumberTheory.ABC.Polar.SlotOp.noConfusion OAI.NumberTheory.ABC.Polar.SlotOp.one OAI.NumberTheory.ABC.Polar.SlotOp.outside OAI.NumberTheory.ABC.Polar.SlotOp.rec OAI.NumberTheory.ABC.Polar.SlotOp.recOn
D 83-136 OAI.NumberTheory.ABC.Polar.slotOp_nonempty
```

### `vendor/OAI/NumberTheory/ABC/Polar/RetractionTriangular.lean`

```text
E 14-14 OAI.NumberTheory.ABC.Polar.Triangular._aux_OAI_NumberTheory_ABC_Polar_RetractionTriangular___macroRules__private_OAI_NumberTheory_ABC_Polar_RetractionTriangular_0_OAI_NumberTheory_ABC_Polar_Triangular_termPI_1 OAI.NumberTheory.ABC.Polar.Triangular._aux_OAI_NumberTheory_ABC_Polar_RetractionTriangular___unexpand_MvPolynomial_1 OAI.NumberTheory.ABC.Polar.Triangular.termPI
E 15-15 OAI.NumberTheory.ABC.Polar.Triangular._aux_OAI_NumberTheory_ABC_Polar_RetractionTriangular___macroRules__private_OAI_NumberTheory_ABC_Polar_RetractionTriangular_0_OAI_NumberTheory_ABC_Polar_Triangular_termPJ_1 OAI.NumberTheory.ABC.Polar.Triangular._aux_OAI_NumberTheory_ABC_Polar_RetractionTriangular___unexpand_MvPolynomial_2 OAI.NumberTheory.ABC.Polar.Triangular.termPJ
D 17-18 OAI.NumberTheory.ABC.Polar.Triangular.slot
D 22-24 OAI.NumberTheory.ABC.Polar.Triangular.linear
D 28-30 OAI.NumberTheory.ABC.Polar.Triangular.system
D 32-43 OAI.NumberTheory.ABC.Polar.Triangular.PartialRetraction OAI.NumberTheory.ABC.Polar.Triangular.PartialRetraction.L OAI.NumberTheory.ABC.Polar.Triangular.PartialRetraction.casesOn OAI.NumberTheory.ABC.Polar.Triangular.PartialRetraction.homog OAI.NumberTheory.ABC.Polar.Triangular.PartialRetraction.intertwines OAI.NumberTheory.ABC.Polar.Triangular.PartialRetraction.kill OAI.NumberTheory.ABC.Polar.Triangular.PartialRetraction.mk OAI.NumberTheory.ABC.Polar.Triangular.PartialRetraction.mk.noConfusion OAI.NumberTheory.ABC.Polar.Triangular.PartialRetraction.noConfusion OAI.NumberTheory.ABC.Polar.Triangular.PartialRetraction.one OAI.NumberTheory.ABC.Polar.Triangular.PartialRetraction.rec OAI.NumberTheory.ABC.Polar.Triangular.PartialRetraction.recOn
D 45-71 OAI.NumberTheory.ABC.Polar.Triangular.start
D 76-80 OAI.NumberTheory.ABC.Polar.Triangular.outside_X
D 82-96 OAI.NumberTheory.ABC.Polar.Triangular.outside_system
D 98-131 OAI.NumberTheory.ABC.Polar.Triangular.step
D 134-138 OAI.NumberTheory.ABC.Polar.Triangular.finish
D 142-165 OAI.NumberTheory.ABC.Polar.triRetraction_theorem
```

### `vendor/OAI/NumberTheory/ABC/Polar/Signs.lean`

```text
D 33-89 OAI.NumberTheory.ABC.Polar.Signs.criterion
D 97-106 OAI.NumberTheory.ABC.Polar.Signs.sidon
D 108-122 OAI.NumberTheory.ABC.Polar.Signs.exists_char
D 124-157 OAI.NumberTheory.ABC.Polar.Signs.bch
D 164-177 OAI.NumberTheory.ABC.Polar.signs
```

### `vendor/OAI/NumberTheory/ABC/Polar/Statement.lean`

```text
D 22-30 OAI.NumberTheory.ABC.Polar.Polarization OAI.NumberTheory.ABC.Polar.Polarization.T OAI.NumberTheory.ABC.Polar.Polarization.casesOn OAI.NumberTheory.ABC.Polar.Polarization.deg OAI.NumberTheory.ABC.Polar.Polarization.jet OAI.NumberTheory.ABC.Polar.Polarization.mk OAI.NumberTheory.ABC.Polar.Polarization.mk.noConfusion OAI.NumberTheory.ABC.Polar.Polarization.noConfusion OAI.NumberTheory.ABC.Polar.Polarization.one OAI.NumberTheory.ABC.Polar.Polarization.rec OAI.NumberTheory.ABC.Polar.Polarization.recOn
D 32-40 OAI.NumberTheory.ABC.Polar.PolarStatement
```

### `vendor/OAI/NumberTheory/ABC/Probes.lean`

```text
D 26-59 OAI.NumberTheory.ABC.LooseProbeData OAI.NumberTheory.ABC.LooseProbeData.Alt OAI.NumberTheory.ABC.LooseProbeData.Col OAI.NumberTheory.ABC.LooseProbeData.Row OAI.NumberTheory.ABC.LooseProbeData.altDec OAI.NumberTheory.ABC.LooseProbeData.altFin OAI.NumberTheory.ABC.LooseProbeData.altNe OAI.NumberTheory.ABC.LooseProbeData.another OAI.NumberTheory.ABC.LooseProbeData.aspect OAI.NumberTheory.ABC.LooseProbeData.casesOn OAI.NumberTheory.ABC.LooseProbeData.colDec OAI.NumberTheory.ABC.LooseProbeData.colFin OAI.NumberTheory.ABC.LooseProbeData.colNe OAI.NumberTheory.ABC.LooseProbeData.disjoint OAI.NumberTheory.ABC.LooseProbeData.first OAI.NumberTheory.ABC.LooseProbeData.h OAI.NumberTheory.ABC.LooseProbeData.h_pos OAI.NumberTheory.ABC.LooseProbeData.halt OAI.NumberTheory.ABC.LooseProbeData.mk OAI.NumberTheory.ABC.LooseProbeData.mk.noConfusion OAI.NumberTheory.ABC.LooseProbeData.noConfusion OAI.NumberTheory.ABC.LooseProbeData.probe OAI.NumberTheory.ABC.LooseProbeData.rec OAI.NumberTheory.ABC.LooseProbeData.recOn OAI.NumberTheory.ABC.LooseProbeData.rowDec OAI.NumberTheory.ABC.LooseProbeData.rowFin OAI.NumberTheory.ABC.LooseProbeData.rowNe OAI.NumberTheory.ABC.LooseProbeData.upper
D 67-71 OAI.NumberTheory.ABC.LooseProbeData.Saves
D 82-85 OAI.NumberTheory.ABC.LooseProbeData.Wins OAI.NumberTheory.ABC.LooseProbeData.Wins.casesOn OAI.NumberTheory.ABC.LooseProbeData.Wins.mk OAI.NumberTheory.ABC.LooseProbeData.Wins.rec OAI.NumberTheory.ABC.LooseProbeData.Wins.recOn OAI.NumberTheory.ABC.LooseProbeData.Wins.saving OAI.NumberTheory.ABC.LooseProbeData.Wins.sep
D 87-91 OAI.NumberTheory.ABC.ProbeData OAI.NumberTheory.ABC.ProbeData.casesOn OAI.NumberTheory.ABC.ProbeData.h_sep OAI.NumberTheory.ABC.ProbeData.mk OAI.NumberTheory.ABC.ProbeData.mk.noConfusion OAI.NumberTheory.ABC.ProbeData.noConfusion OAI.NumberTheory.ABC.ProbeData.rec OAI.NumberTheory.ABC.ProbeData.recOn OAI.NumberTheory.ABC.ProbeData.saving OAI.NumberTheory.ABC.ProbeData.toLooseProbeData
D 93-95 OAI.NumberTheory.ABC.ProbeData.wins
```

### `vendor/OAI/NumberTheory/ABC/Rational/Base.lean`

Omitted.

### `vendor/OAI/NumberTheory/ABC/Rational/BaseBounds.lean`

Omitted.

### `vendor/OAI/NumberTheory/ABC/Rational/Evaluation.lean`

```text
D 29-31 OAI.NumberTheory.ABC.Rational.Evaluation.evalDet
D 33-39 OAI.NumberTheory.ABC.Rational.Evaluation.map_evalDet
D 43-55 OAI.NumberTheory.ABC.Rational.Evaluation.exists_evalDet
D 57-68 OAI.NumberTheory.ABC.Rational.Evaluation.avoids_of_evalDet
```

### `vendor/OAI/NumberTheory/ABC/Rational/Form.lean`

Omitted.

### `vendor/OAI/NumberTheory/ABC/Rational/Probe.lean`

Omitted.

### `vendor/OAI/NumberTheory/ABC/Rational/ProbesBounds.lean`

Omitted.

### `vendor/OAI/NumberTheory/ABC/Rational/ProbesCodes.lean`

Omitted.

### `vendor/OAI/NumberTheory/ABC/Rational/ProbesDigits.lean`

```text
D 28-30 OAI.NumberTheory.ABC.Rational.Probes.Digits.poly
D 32-39 OAI.NumberTheory.ABC.Rational.Probes.Digits.degree
D 49-49 OAI.NumberTheory.ABC.Rational.Probes.Digits.base
D 51-52 OAI.NumberTheory.ABC.Rational.Probes.Digits.base_le
D 54-70 OAI.NumberTheory.ABC.Rational.Probes.Digits.write
```

### `vendor/OAI/NumberTheory/ABC/Rational/ProbesDimensions.lean`

```text
D 25-34 OAI.NumberTheory.ABC.Rational.Probes.ascFactorial_bound
D 36-45 OAI.NumberTheory.ABC.Rational.Probes.compare_card
```

### `vendor/OAI/NumberTheory/ABC/Rational/Saving.lean`

Omitted.

### `vendor/OAI/NumberTheory/ABC/Rational/SignedDigits.lean`

```text
D 21-22 OAI.NumberTheory.ABC.Rational.SignedDigits.Vars
D 24-25 OAI.NumberTheory.ABC.Rational.SignedDigits.readDigit
D 27-28 OAI.NumberTheory.ABC.Rational.SignedDigits.degree_readDigit
D 30-46 OAI.NumberTheory.ABC.Rational.SignedDigits.realize
```

### `vendor/OAI/NumberTheory/ABC/Residual/HassePower.lean`

```text
D 24-45 OAI.NumberTheory.ABC.Residual.dvd_coeff_pow
D 47-63 OAI.NumberTheory.ABC.Residual.dvd_coeff_prod_pow_mul
D 65-71 OAI.NumberTheory.ABC.Residual.dvd_hasse_prod_pow_mul
```

### `vendor/OAI/NumberTheory/ABC/Scale.lean`

```text
D 19-26 OAI.NumberTheory.ABC.Scale OAI.NumberTheory.ABC.Scale.S OAI.NumberTheory.ABC.Scale.casesOn OAI.NumberTheory.ABC.Scale.hS OAI.NumberTheory.ABC.Scale.hn OAI.NumberTheory.ABC.Scale.mk OAI.NumberTheory.ABC.Scale.mk.noConfusion OAI.NumberTheory.ABC.Scale.n OAI.NumberTheory.ABC.Scale.noConfusion OAI.NumberTheory.ABC.Scale.rec OAI.NumberTheory.ABC.Scale.recOn
D 32-33 OAI.NumberTheory.ABC.Scale.Cstar
D 35-36 OAI.NumberTheory.ABC.Scale.rho
D 38-39 OAI.NumberTheory.ABC.Scale.zeta
D 41-42 OAI.NumberTheory.ABC.Scale.B
D 44-45 OAI.NumberTheory.ABC.Scale.mstar
D 47-48 OAI.NumberTheory.ABC.Scale.separation
D 50-51 OAI.NumberTheory.ABC.Scale.N
D 53-54 OAI.NumberTheory.ABC.Scale.gamma
D 56-57 OAI.NumberTheory.ABC.Scale.a
D 59-60 OAI.NumberTheory.ABC.Scale.beta
D 62-63 OAI.NumberTheory.ABC.Scale.lam
D 65-66 OAI.NumberTheory.ABC.Scale.kappa
D 68-69 OAI.NumberTheory.ABC.Scale.cmask
```

### `vendor/OAI/NumberTheory/ABC/ScaleBounds.lean`

```text
D 13-13 OAI.NumberTheory.ABC.Scale.S_pos
D 14-14 OAI.NumberTheory.ABC.Scale.S_gt_one
D 15-15 OAI.NumberTheory.ABC.Scale.n_pos
D 17-17 OAI.NumberTheory.ABC.Scale.Cstar_pos
D 18-18 OAI.NumberTheory.ABC.Scale.rho_pos
D 19-19 OAI.NumberTheory.ABC.Scale.zeta_pos
D 20-20 OAI.NumberTheory.ABC.Scale.zeta_lt_one
D 21-21 OAI.NumberTheory.ABC.Scale.zeta_le_one
D 23-23 OAI.NumberTheory.ABC.Scale.B_pos
D 24-24 OAI.NumberTheory.ABC.Scale.mstar_pos
D 25-25 OAI.NumberTheory.ABC.Scale.N_pos
D 27-27 OAI.NumberTheory.ABC.Scale.instNeZeroNatN
D 29-29 OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1
D 36-36 OAI.NumberTheory.ABC.Scale.gamma_pos
D 37-37 OAI.NumberTheory.ABC.Scale.a_pos
D 38-38 OAI.NumberTheory.ABC.Scale.beta_pos
D 39-39 OAI.NumberTheory.ABC.Scale.lam_pos
D 40-40 OAI.NumberTheory.ABC.Scale.kappa_pos
D 41-41 OAI.NumberTheory.ABC.Scale.cmask_pos
D 48-51 OAI.NumberTheory.ABC.Scale.mstar_gt_one
```

### `vendor/OAI/NumberTheory/ABC/ScaleLogs.lean`

```text
D 12-14 OAI.NumberTheory.ABC.Scale.ceil_exp_le
D 16-21 OAI.NumberTheory.ABC.Scale.log_ceil_exp_le
D 27-27 OAI.NumberTheory.ABC.Scale.one_le_S
D 28-28 OAI.NumberTheory.ABC.Scale.one_le_B
D 29-30 OAI.NumberTheory.ABC.Scale.one_le_nB
D 32-33 OAI.NumberTheory.ABC.Scale.mstar_le
D 35-36 OAI.NumberTheory.ABC.Scale.le_log_mstar
D 38-40 OAI.NumberTheory.ABC.Scale.log_mstar_le
D 42-44 OAI.NumberTheory.ABC.Scale.log_N_le
```

### `vendor/OAI/NumberTheory/ABC/ScalePower.lean`

```text
D 12-18 OAI.NumberTheory.ABC.Scale.mul_power_le
```

### `vendor/OAI/NumberTheory/ABC/Seed.lean`

```text
D 14-44 OAI.NumberTheory.ABC.Seed OAI.NumberTheory.ABC.Seed.Axis OAI.NumberTheory.ABC.Seed.H OAI.NumberTheory.ABC.Seed.H_ge_log OAI.NumberTheory.ABC.Seed.H_ge_sq OAI.NumberTheory.ABC.Seed.H_sep OAI.NumberTheory.ABC.Seed.Q OAI.NumberTheory.ABC.Seed.axisDec OAI.NumberTheory.ABC.Seed.axisFin OAI.NumberTheory.ABC.Seed.axisNe OAI.NumberTheory.ABC.Seed.card_le_Q OAI.NumberTheory.ABC.Seed.casesOn OAI.NumberTheory.ABC.Seed.k OAI.NumberTheory.ABC.Seed.k_lo OAI.NumberTheory.ABC.Seed.mk OAI.NumberTheory.ABC.Seed.mk.noConfusion OAI.NumberTheory.ABC.Seed.n_mult OAI.NumberTheory.ABC.Seed.noConfusion OAI.NumberTheory.ABC.Seed.power_two OAI.NumberTheory.ABC.Seed.rec OAI.NumberTheory.ABC.Seed.recOn OAI.NumberTheory.ABC.Seed.s OAI.NumberTheory.ABC.Seed.s_hi OAI.NumberTheory.ABC.Seed.s_lo OAI.NumberTheory.ABC.Seed.small OAI.NumberTheory.ABC.Seed.two_le_Q OAI.NumberTheory.ABC.Seed.z
```

### `vendor/OAI/NumberTheory/ABC/Split/Core.lean`

```text
D 23-26 OAI.NumberTheory.ABC.Split.Mixed
D 30-31 OAI.NumberTheory.ABC.Split.ordinary
D 33-35 OAI.NumberTheory.ABC.Split.ordShift
D 37-39 OAI.NumberTheory.ABC.Split.WittDeg
D 41-45 OAI.NumberTheory.ABC.Split.Rect
D 47-49 OAI.NumberTheory.ABC.Split.coeff_ordinary
D 51-53 OAI.NumberTheory.ABC.Split.ordinary_monomial
D 55-57 OAI.NumberTheory.ABC.Split.ordinary_translate
D 59-61 OAI.NumberTheory.ABC.Split.totalDegree_ordinary
D 63-65 OAI.NumberTheory.ABC.Split.ordShift_C
D 67-69 OAI.NumberTheory.ABC.Split.ordShift_X
```

### `vendor/OAI/NumberTheory/ABC/Split/Displacement.lean`

```text
D 15-15 OAI.NumberTheory.ABC.Split.P
D 17-17 OAI.NumberTheory.ABC.Split.P_nonneg
D 19-20 OAI.NumberTheory.ABC.Split.P_pos
D 22-23 OAI.NumberTheory.ABC.Split.basePow
D 25-26 OAI.NumberTheory.ABC.Split.displacement
D 28-32 OAI.NumberTheory.ABC.Split.homog_basePow
D 34-38 OAI.NumberTheory.ABC.Split.degree_displacement
D 42-44 OAI.NumberTheory.ABC.Split.JointLow
D 48-50 OAI.NumberTheory.ABC.Split.JointLow.sub
D 52-61 OAI.NumberTheory.ABC.Split.JointLow.mul
D 63-70 OAI.NumberTheory.ABC.Split.JointLow.C
D 72-74 OAI.NumberTheory.ABC.Split.JointLow.one
D 76-84 OAI.NumberTheory.ABC.Split.JointLow.X
D 86-91 OAI.NumberTheory.ABC.Split.JointLow.rect
D 95-97 OAI.NumberTheory.ABC.Split.center
D 101-105 OAI.NumberTheory.ABC.Split.shift_basePow
D 107-112 OAI.NumberTheory.ABC.Split.jointLow_atom
D 114-121 OAI.NumberTheory.ABC.Split.jointLow_displacement
D 123-135 OAI.NumberTheory.ABC.Split.rect_displacement
```

### `vendor/OAI/NumberTheory/ABC/Split/DisplacementEncoding.lean`

```text
D 34-37 OAI.NumberTheory.ABC.Split.DisplacementAgreement
D 39-44 OAI.NumberTheory.ABC.Split.DisplacementEncoded
D 49-51 OAI.NumberTheory.ABC.Split.DisplacementEncoded.of_matches_zero
D 53-54 OAI.NumberTheory.ABC.Split.DisplacementEncoded.zero
D 56-63 OAI.NumberTheory.ABC.Split.DisplacementEncoded.add
D 65-68 OAI.NumberTheory.ABC.Split.DisplacementEncoded.sum
D 70-97 OAI.NumberTheory.ABC.Split.displacementEncoded_term
D 99-134 OAI.NumberTheory.ABC.Split.displacementEncoded_residual
D 136-170 OAI.NumberTheory.ABC.Split.displacementEncoded_prod
D 172-178 OAI.NumberTheory.ABC.Split.rectCon
D 180-187 OAI.NumberTheory.ABC.Split.DisplacementAgreement.rect
```

### `vendor/OAI/NumberTheory/ABC/Split/Factor.lean`

```text
D 13-61 OAI.NumberTheory.ABC.Split.factor_base
```

### `vendor/OAI/NumberTheory/ABC/Split/Pairing.lean`

```text
D 27-42 OAI.NumberTheory.ABC.Split.pairing_coeff
```

### `vendor/OAI/NumberTheory/ABC/Split/Rect.lean`

```text
D 24-25 OAI.NumberTheory.ABC.Split.WittDeg.mono
D 27-28 OAI.NumberTheory.ABC.Split.WittDeg.zero
D 30-31 OAI.NumberTheory.ABC.Split.WittDeg.add
D 33-34 OAI.NumberTheory.ABC.Split.WittDeg.sub
D 36-41 OAI.NumberTheory.ABC.Split.WittDeg.mul
D 43-49 OAI.NumberTheory.ABC.Split.WittDeg.C
D 51-52 OAI.NumberTheory.ABC.Split.WittDeg.one
D 54-60 OAI.NumberTheory.ABC.Split.WittDeg.X
D 62-64 OAI.NumberTheory.ABC.Split.WittDeg.ordinary
D 68-69 OAI.NumberTheory.ABC.Split.Rect.refl
D 71-72 OAI.NumberTheory.ABC.Split.Rect.symm
D 74-76 OAI.NumberTheory.ABC.Split.Rect.trans
D 78-84 OAI.NumberTheory.ABC.Split.Rect.C
D 86-90 OAI.NumberTheory.ABC.Split.Rect.add
D 92-101 OAI.NumberTheory.ABC.Split.Rect.mul
D 107-109 OAI.NumberTheory.ABC.Split.Rect.mul_right
```

### `vendor/OAI/NumberTheory/ABC/Split/Taylor.lean`

```text
D 24-26 OAI.NumberTheory.ABC.Split.disp
D 28-39 OAI.NumberTheory.ABC.Split.taylor
D 41-46 OAI.NumberTheory.ABC.Split.totalDegree_disp
D 48-62 OAI.NumberTheory.ABC.Split.totalDegree_hasse_quot
D 64-83 OAI.NumberTheory.ABC.Split.disp_induction
```

### `vendor/OAI/NumberTheory/ABC/Transport/BoxArithmetic.lean`

```text
D 22-25 OAI.NumberTheory.ABC.Transport.BoxAux.one_plus_exp_le
D 27-30 OAI.NumberTheory.ABC.Transport.BoxAux.ceil_exp_le
D 32-43 OAI.NumberTheory.ABC.Transport.BoxAux.budget_length
D 45-51 OAI.NumberTheory.ABC.Transport.BoxAux.budget_card
D 53-56 OAI.NumberTheory.ABC.Transport.BoxAux.Scales OAI.NumberTheory.ABC.Transport.BoxAux.Scales.L_eq OAI.NumberTheory.ABC.Transport.BoxAux.Scales.casesOn OAI.NumberTheory.ABC.Transport.BoxAux.Scales.d_ge OAI.NumberTheory.ABC.Transport.BoxAux.Scales.mk OAI.NumberTheory.ABC.Transport.BoxAux.Scales.rec OAI.NumberTheory.ABC.Transport.BoxAux.Scales.recOn OAI.NumberTheory.ABC.Transport.BoxAux.Scales.s_ge
D 61-71 OAI.NumberTheory.ABC.Transport.BoxAux.Scales.of_ge
D 76-77 OAI.NumberTheory.ABC.Transport.BoxAux.Scales.d_ge'
D 79-80 OAI.NumberTheory.ABC.Transport.BoxAux.Scales.d_nonneg
D 82-84 OAI.NumberTheory.ABC.Transport.BoxAux.Scales.large_gap
D 86-87 OAI.NumberTheory.ABC.Transport.BoxAux.Scales.L_one
D 89-89 OAI.NumberTheory.ABC.Transport.BoxAux.Scales.L_nonneg
D 91-92 OAI.NumberTheory.ABC.Transport.BoxAux.Scales.gap_size
D 94-96 OAI.NumberTheory.ABC.Transport.BoxAux.Scales.conj_budget
D 98-111 OAI.NumberTheory.ABC.Transport.BoxAux.Scales.boundary_budget
D 113-135 OAI.NumberTheory.ABC.Transport.BoxAux.Scales.prefix_budget
```

### `vendor/OAI/NumberTheory/ABC/Transport/BoxBoundary.lean`

```text
D 32-34 OAI.NumberTheory.ABC.Transport.Box.root_card_aux
D 36-42 OAI.NumberTheory.ABC.Transport.Box.width_le
D 44-58 OAI.NumberTheory.ABC.Transport.Box.card_bound
D 60-62 OAI.NumberTheory.ABC.Transport.Box.entry_val
D 64-71 OAI.NumberTheory.ABC.Transport.Box.val_injective
D 73-75 OAI.NumberTheory.ABC.Transport.Box.coord_lt
D 77-84 OAI.NumberTheory.ABC.Transport.Box.val_exists
D 86-96 OAI.NumberTheory.ABC.Transport.Box.bound_box_sub
D 98-102 OAI.NumberTheory.ABC.Transport.Box.bound_box
D 104-106 OAI.NumberTheory.ABC.Transport.Box.margin
D 108-110 OAI.NumberTheory.ABC.Transport.Box.boundary
D 113-129 OAI.NumberTheory.ABC.Transport.Box.rare_boundary
D 131-139 OAI.NumberTheory.ABC.Transport.Box.boundary_card
D 141-160 OAI.NumberTheory.ABC.Transport.Box.match_of_displacement
D 162-169 OAI.NumberTheory.ABC.Transport.Box.match_left
D 171-178 OAI.NumberTheory.ABC.Transport.Box.match_right
```

### `vendor/OAI/NumberTheory/ABC/Transport/BoxDilation.lean`

```text
D 28-28 OAI.NumberTheory.ABC.Transport.BoxAux.RM
D 32-34 OAI.NumberTheory.ABC.Transport.BoxAux.dilUT
D 36-40 OAI.NumberTheory.ABC.Transport.BoxAux.dil
D 42-45 OAI.NumberTheory.ABC.Transport.BoxAux.dil_root
D 47-55 OAI.NumberTheory.ABC.Transport.BoxAux.dil_tri
D 57-59 OAI.NumberTheory.ABC.Transport.BoxAux.Bound
D 63-64 OAI.NumberTheory.ABC.Transport.BoxAux.Bound.mono
D 66-78 OAI.NumberTheory.ABC.Transport.BoxAux.Bound.mul
D 82-97 OAI.NumberTheory.ABC.Transport.BoxAux.bound_dil_sub
D 99-106 OAI.NumberTheory.ABC.Transport.BoxAux.Bound.of_sub
D 108-115 OAI.NumberTheory.ABC.Transport.BoxAux.Bound.root_sub
D 117-123 OAI.NumberTheory.ABC.Transport.BoxAux.bound_conj
D 125-147 OAI.NumberTheory.ABC.Transport.BoxAux.bound_prod
D 151-160 OAI.NumberTheory.ABC.Transport.BoxAux.bound_pow
```

### `vendor/OAI/NumberTheory/ABC/Transport/BoxMain.lean`

```text
D 25-27 OAI.NumberTheory.ABC.Transport.length_bound
D 29-42 OAI.NumberTheory.ABC.Transport.mask_cost
D 44-56 OAI.NumberTheory.ABC.Transport.bound_elem
D 58-62 OAI.NumberTheory.ABC.Transport.size_letter
D 64-72 OAI.NumberTheory.ABC.Transport.bound_prefix
D 74-86 OAI.NumberTheory.ABC.Transport.node_match
D 88-89 OAI.NumberTheory.ABC.Transport.leak_eq
D 91-92 OAI.NumberTheory.ABC.Transport.step_eq
D 94-125 OAI.NumberTheory.ABC.Transport.boxTheorems
```

### `vendor/OAI/NumberTheory/ABC/Transport/BoxSpec.lean`

```text
D 30-32 OAI.NumberTheory.ABC.Transport.boxWidth
D 34-36 OAI.NumberTheory.ABC.Transport.Box OAI.NumberTheory.ABC.Transport.Box.casesOn OAI.NumberTheory.ABC.Transport.Box.coord OAI.NumberTheory.ABC.Transport.Box.mk OAI.NumberTheory.ABC.Transport.Box.mk.noConfusion OAI.NumberTheory.ABC.Transport.Box.noConfusion OAI.NumberTheory.ABC.Transport.Box.rec OAI.NumberTheory.ABC.Transport.Box.recOn
D 42-43 OAI.NumberTheory.ABC.Transport.Box.equivCoord
D 45-46 OAI.NumberTheory.ABC.Transport.Box.instFintype
D 48-49 OAI.NumberTheory.ABC.Transport.Box.instNonempty
D 51-53 OAI.NumberTheory.ABC.Transport.Box.val
D 57-58 OAI.NumberTheory.ABC.Transport.wordLength
D 60-88 OAI.NumberTheory.ABC.Transport.BoxTheorems OAI.NumberTheory.ABC.Transport.BoxTheorems.casesOn OAI.NumberTheory.ABC.Transport.BoxTheorems.exists_word OAI.NumberTheory.ABC.Transport.BoxTheorems.log_card OAI.NumberTheory.ABC.Transport.BoxTheorems.match_central OAI.NumberTheory.ABC.Transport.BoxTheorems.match_mul OAI.NumberTheory.ABC.Transport.BoxTheorems.mk OAI.NumberTheory.ABC.Transport.BoxTheorems.rec OAI.NumberTheory.ABC.Transport.BoxTheorems.recOn OAI.NumberTheory.ABC.Transport.BoxTheorems.wordLength_le
```

### `vendor/OAI/NumberTheory/ABC/Transport/BoxWord.lean`

```text
D 37-48 OAI.NumberTheory.ABC.Transport.BoxAux.elem_commutator
D 50-79 OAI.NumberTheory.ABC.Transport.BoxAux.mem_pow_card_root
D 82-87 OAI.NumberTheory.ABC.Transport.BoxAux.simple_of_step_one
D 89-98 OAI.NumberTheory.ABC.Transport.BoxAux.split_right
D 100-102 OAI.NumberTheory.ABC.Transport.BoxAux.letters
D 104-105 OAI.NumberTheory.ABC.Transport.BoxAux.one_letters
D 107-113 OAI.NumberTheory.ABC.Transport.BoxAux.inv_letters_pow
D 115-123 OAI.NumberTheory.ABC.Transport.BoxAux.comm_cost
D 125-151 OAI.NumberTheory.ABC.Transport.BoxAux.elem_cost
D 153-179 OAI.NumberTheory.ABC.Transport.BoxAux.prefixes
```

### `vendor/OAI/NumberTheory/ABC/Transport/Core.lean`

```text
D 30-34 OAI.NumberTheory.ABC.Transport.discrepancy
D 36-38 OAI.NumberTheory.ABC.Transport.red
D 40-42 OAI.NumberTheory.ABC.Transport.RowCost
D 44-46 OAI.NumberTheory.ABC.Transport.Match
D 48-50 OAI.NumberTheory.ABC.Transport.EvenFibers
```

### `vendor/OAI/NumberTheory/ABC/Transport/Defs.lean`

```text
D 30-34 OAI.NumberTheory.ABC.Transport.Leaks
D 36-41 OAI.NumberTheory.ABC.Transport.Good OAI.NumberTheory.ABC.Transport.Good.casesOn OAI.NumberTheory.ABC.Transport.Good.det_ne OAI.NumberTheory.ABC.Transport.Good.leaks OAI.NumberTheory.ABC.Transport.Good.mk OAI.NumberTheory.ABC.Transport.Good.rec OAI.NumberTheory.ABC.Transport.Good.recOn OAI.NumberTheory.ABC.Transport.Good.row
D 43-45 OAI.NumberTheory.ABC.Transport.Trip
D 47-50 OAI.NumberTheory.ABC.Transport.Ride OAI.NumberTheory.ABC.Transport.Ride.backward OAI.NumberTheory.ABC.Transport.Ride.casesOn OAI.NumberTheory.ABC.Transport.Ride.forward OAI.NumberTheory.ABC.Transport.Ride.mk OAI.NumberTheory.ABC.Transport.Ride.rec OAI.NumberTheory.ABC.Transport.Ride.recOn
D 52-59 OAI.NumberTheory.ABC.Transport.Shuttle OAI.NumberTheory.ABC.Transport.Shuttle.casesOn OAI.NumberTheory.ABC.Transport.Shuttle.left OAI.NumberTheory.ABC.Transport.Shuttle.mk OAI.NumberTheory.ABC.Transport.Shuttle.pos OAI.NumberTheory.ABC.Transport.Shuttle.rec OAI.NumberTheory.ABC.Transport.Shuttle.recOn OAI.NumberTheory.ABC.Transport.Shuttle.ride OAI.NumberTheory.ABC.Transport.Shuttle.right
```

### `vendor/OAI/NumberTheory/ABC/Transport/EvenFibers.lean`

```text
D 23-32 OAI.NumberTheory.ABC.Transport.EvenFibers.of_prod
D 34-35 OAI.NumberTheory.ABC.Transport.EvenFibers.equiv
D 37-37 OAI.NumberTheory.ABC.Transport.EvenFibers.id
D 39-40 OAI.NumberTheory.ABC.Transport.EvenFibers.fst
D 42-43 OAI.NumberTheory.ABC.Transport.EvenFibers.snd
D 47-54 OAI.NumberTheory.ABC.Transport.EvenFibers.card_mul
D 56-59 OAI.NumberTheory.ABC.Transport.EvenFibers.card_fiber
D 61-67 OAI.NumberTheory.ABC.Transport.EvenFibers.exists_prod
D 69-72 OAI.NumberTheory.ABC.Transport.EvenFibers.dvd
D 74-78 OAI.NumberTheory.ABC.Transport.EvenFibers.exists_of_dvd
D 80-87 OAI.NumberTheory.ABC.Transport.EvenFibers.comp
D 89-95 OAI.NumberTheory.ABC.Transport.EvenFibers.exists_perm
```

### `vendor/OAI/NumberTheory/ABC/Transport/ExpansionMain.lean`

```text
D 14-15 OAI.NumberTheory.ABC.Transport.Expansion.proved
```

### `vendor/OAI/NumberTheory/ABC/Transport/ExpansionPath.lean`

```text
D 38-45 OAI.NumberTheory.ABC.Transport.Expansion.batch_right
D 51-57 OAI.NumberTheory.ABC.Transport.Expansion.Lines OAI.NumberTheory.ABC.Transport.Expansion.Lines.casesOn OAI.NumberTheory.ABC.Transport.Expansion.Lines.mk OAI.NumberTheory.ABC.Transport.Expansion.Lines.rec OAI.NumberTheory.ABC.Transport.Expansion.Lines.recOn OAI.NumberTheory.ABC.Transport.Expansion.Lines.ride OAI.NumberTheory.ABC.Transport.Expansion.Lines.small
D 61-85 OAI.NumberTheory.ABC.Transport.Expansion.letter
D 91-114 OAI.NumberTheory.ABC.Transport.Expansion.word
D 116-135 OAI.NumberTheory.ABC.Transport.Expansion.word_shuttle
D 146-192 OAI.NumberTheory.ABC.Transport.Expansion.step
D 194-216 OAI.NumberTheory.ABC.Transport.Expansion.path
D 220-234 OAI.NumberTheory.ABC.Transport.Expansion.of_geometry_hermite
```

### `vendor/OAI/NumberTheory/ABC/Transport/ExpansionSchedule.lean`

```text
D 25-26 OAI.NumberTheory.ABC.Transport.Expansion.level
D 28-29 OAI.NumberTheory.ABC.Transport.Expansion.strip
D 31-34 OAI.NumberTheory.ABC.Transport.Expansion.fee
D 36-39 OAI.NumberTheory.ABC.Transport.Expansion.charge
D 41-54 OAI.NumberTheory.ABC.Transport.Expansion.Funded OAI.NumberTheory.ABC.Transport.Expansion.Funded.casesOn OAI.NumberTheory.ABC.Transport.Expansion.Funded.height OAI.NumberTheory.ABC.Transport.Expansion.Funded.leakage OAI.NumberTheory.ABC.Transport.Expansion.Funded.mk OAI.NumberTheory.ABC.Transport.Expansion.Funded.offsets OAI.NumberTheory.ABC.Transport.Expansion.Funded.pos OAI.NumberTheory.ABC.Transport.Expansion.Funded.rec OAI.NumberTheory.ABC.Transport.Expansion.Funded.recOn OAI.NumberTheory.ABC.Transport.Expansion.Funded.scale OAI.NumberTheory.ABC.Transport.Expansion.Funded.small OAI.NumberTheory.ABC.Transport.Expansion.Funded.tiny
D 56-60 OAI.NumberTheory.ABC.Transport.Expansion.PathBudgets
D 62-64 OAI.NumberTheory.ABC.Transport.Expansion.Scheduled
D 66-70 OAI.NumberTheory.ABC.Transport.Expansion.ScheduledWithLowerBound
```

### `vendor/OAI/NumberTheory/ABC/Transport/ExpansionScheduleProof.lean`

```text
D 32-35 OAI.NumberTheory.ABC.Transport.Expansion.level_succ
D 37-37 OAI.NumberTheory.ABC.Transport.Expansion.overhead
D 39-42 OAI.NumberTheory.ABC.Transport.Expansion.Large OAI.NumberTheory.ABC.Transport.Expansion.Large.bound OAI.NumberTheory.ABC.Transport.Expansion.Large.casesOn OAI.NumberTheory.ABC.Transport.Expansion.Large.initial OAI.NumberTheory.ABC.Transport.Expansion.Large.mk OAI.NumberTheory.ABC.Transport.Expansion.Large.rec OAI.NumberTheory.ABC.Transport.Expansion.Large.recOn OAI.NumberTheory.ABC.Transport.Expansion.Large.s_min
D 50-50 OAI.NumberTheory.ABC.Transport.Expansion.Large.s_one
D 51-51 OAI.NumberTheory.ABC.Transport.Expansion.Large.s_pos
D 52-52 OAI.NumberTheory.ABC.Transport.Expansion.Large.R_one
D 53-53 OAI.NumberTheory.ABC.Transport.Expansion.Large.R_pos
D 55-68 OAI.NumberTheory.ABC.Transport.Expansion.Large.log_overhead_large
D 70-74 OAI.NumberTheory.ABC.Transport.Expansion.Large.base_bound
D 76-78 OAI.NumberTheory.ABC.Transport.Expansion.Large.overhead_large
D 80-82 OAI.NumberTheory.ABC.Transport.Expansion.Large.overhead_bound
D 84-87 OAI.NumberTheory.ABC.Transport.Expansion.Large.overhead_one
D 89-92 OAI.NumberTheory.ABC.Transport.Expansion.Large.word_bound
D 94-98 OAI.NumberTheory.ABC.Transport.Expansion.Large.L_min
D 100-100 OAI.NumberTheory.ABC.Transport.Expansion.Large.L_pos
D 102-107 OAI.NumberTheory.ABC.Transport.Expansion.Large.strip_suppresses
D 109-115 OAI.NumberTheory.ABC.Transport.Expansion.Large.leak_budget
D 117-123 OAI.NumberTheory.ABC.Transport.Expansion.Large.charge_budget
D 129-144 OAI.NumberTheory.ABC.Transport.Expansion.Large.sigma_small
D 146-159 OAI.NumberTheory.ABC.Transport.Expansion.Large.offsets
D 161-184 OAI.NumberTheory.ABC.Transport.Expansion.Large.leakage
D 186-212 OAI.NumberTheory.ABC.Transport.Expansion.Large.charge_le
D 214-263 OAI.NumberTheory.ABC.Transport.Expansion.Large.funded
D 268-273 OAI.NumberTheory.ABC.Transport.Expansion.Large.level_mono
D 275-277 OAI.NumberTheory.ABC.Transport.Expansion.Large.le_level
D 279-294 OAI.NumberTheory.ABC.Transport.Expansion.Large.strip_step
D 296-308 OAI.NumberTheory.ABC.Transport.Expansion.Large.sum_strip
D 310-324 OAI.NumberTheory.ABC.Transport.Expansion.Large.sqrt_step
D 326-337 OAI.NumberTheory.ABC.Transport.Expansion.Large.sum_sqrt
D 339-374 OAI.NumberTheory.ABC.Transport.Expansion.Large.schedule
D 378-382 OAI.NumberTheory.ABC.Transport.Expansion.scheduled_with_lower_bound
D 384-389 OAI.NumberTheory.ABC.Transport.Expansion.scheduled
```

### `vendor/OAI/NumberTheory/ABC/Transport/ExpansionSpec.lean`

```text
D 13-23 OAI.NumberTheory.ABC.Transport.Expansion.Spec
```

### `vendor/OAI/NumberTheory/ABC/Transport/Good.lean`

```text
D 30-40 OAI.NumberTheory.ABC.Transport.Good.mk'
D 42-49 OAI.NumberTheory.ABC.Transport.Good.mono
D 51-63 OAI.NumberTheory.ABC.Transport.Good.trans
D 65-85 OAI.NumberTheory.ABC.Transport.Good.reindex
D 87-103 OAI.NumberTheory.ABC.Transport.Good.blockDiagonal
D 105-125 OAI.NumberTheory.ABC.Transport.Good.one
D 129-136 OAI.NumberTheory.ABC.Transport.Good.leftTranslate
D 138-144 OAI.NumberTheory.ABC.Transport.Good.eventually_leaks
```

### `vendor/OAI/NumberTheory/ABC/Transport/HermiteHeight.lean`

```text
D 23-24 OAI.NumberTheory.ABC.Transport.Hermite.Bound
D 26-38 OAI.NumberTheory.ABC.Transport.Hermite.factor
D 40-47 OAI.NumberTheory.ABC.Transport.Hermite.factor_pow
D 49-67 OAI.NumberTheory.ABC.Transport.Hermite.fundamental_bound
D 69-96 OAI.NumberTheory.ABC.Transport.Hermite.matrix_height
```

### `vendor/OAI/NumberTheory/ABC/Transport/HermiteLeakage.lean`

```text
D 13-28 OAI.NumberTheory.ABC.Transport.Hermite.Line OAI.NumberTheory.ABC.Transport.Hermite.Line.F OAI.NumberTheory.ABC.Transport.Hermite.Line.casesOn OAI.NumberTheory.ABC.Transport.Hermite.Line.constantCoeff OAI.NumberTheory.ABC.Transport.Hermite.Line.degree OAI.NumberTheory.ABC.Transport.Hermite.Line.left_inv OAI.NumberTheory.ABC.Transport.Hermite.Line.mk OAI.NumberTheory.ABC.Transport.Hermite.Line.mk.noConfusion OAI.NumberTheory.ABC.Transport.Hermite.Line.noConfusion OAI.NumberTheory.ABC.Transport.Hermite.Line.plus OAI.NumberTheory.ABC.Transport.Hermite.Line.rec OAI.NumberTheory.ABC.Transport.Hermite.Line.recOn OAI.NumberTheory.ABC.Transport.Hermite.Line.samples OAI.NumberTheory.ABC.Transport.Hermite.Line.size OAI.NumberTheory.ABC.Transport.Hermite.Line.sub OAI.NumberTheory.ABC.Transport.Hermite.Line.w OAI.NumberTheory.ABC.Transport.Hermite.Line.π
D 35-36 OAI.NumberTheory.ABC.Transport.Hermite.Line.col_mem
D 38-41 OAI.NumberTheory.ABC.Transport.Hermite.Line.project_col
D 45-49 OAI.NumberTheory.ABC.Transport.Hermite.Line.stack
D 52-53 OAI.NumberTheory.ABC.Transport.Hermite.Line.stack_apply
D 56-62 OAI.NumberTheory.ABC.Transport.Hermite.Line.stack_ker
D 64-66 OAI.NumberTheory.ABC.Transport.Hermite.Line.plusSpace
D 68-70 OAI.NumberTheory.ABC.Transport.Hermite.Line.transported
D 72-85 OAI.NumberTheory.ABC.Transport.Hermite.Line.plusSpace_size
D 87-94 OAI.NumberTheory.ABC.Transport.Hermite.Line.transported_size
D 96-101 OAI.NumberTheory.ABC.Transport.Hermite.Line.family
D 103-116 OAI.NumberTheory.ABC.Transport.Hermite.Line.family_mem
D 118-140 OAI.NumberTheory.ABC.Transport.Hermite.Line.family_independent
D 142-151 OAI.NumberTheory.ABC.Transport.Hermite.Line.intersection_lower
D 153-155 OAI.NumberTheory.ABC.Transport.Hermite.Line.joint
D 157-158 OAI.NumberTheory.ABC.Transport.Hermite.Line.project
D 160-167 OAI.NumberTheory.ABC.Transport.Hermite.Line.project_joint
D 169-189 OAI.NumberTheory.ABC.Transport.Hermite.Line.in_transported
D 191-192 OAI.NumberTheory.ABC.Transport.Hermite.Line.delta
D 194-210 OAI.NumberTheory.ABC.Transport.Hermite.Line.col_delta
D 212-227 OAI.NumberTheory.ABC.Transport.Hermite.Line.rank_joint
D 229-239 OAI.NumberTheory.ABC.Transport.Hermite.Line.rank_count
D 241-248 OAI.NumberTheory.ABC.Transport.Hermite.Line.rank_estimate
D 250-256 OAI.NumberTheory.ABC.Transport.Hermite.Line.rank_bound
```

### `vendor/OAI/NumberTheory/ABC/Transport/HermiteMain.lean`

```text
D 23-29 OAI.NumberTheory.ABC.Transport.Hermite.Fits OAI.NumberTheory.ABC.Transport.Hermite.Fits.casesOn OAI.NumberTheory.ABC.Transport.Hermite.Fits.large OAI.NumberTheory.ABC.Transport.Hermite.Fits.loss OAI.NumberTheory.ABC.Transport.Hermite.Fits.many OAI.NumberTheory.ABC.Transport.Hermite.Fits.mk OAI.NumberTheory.ABC.Transport.Hermite.Fits.rec OAI.NumberTheory.ABC.Transport.Hermite.Fits.recOn OAI.NumberTheory.ABC.Transport.Hermite.Fits.small OAI.NumberTheory.ABC.Transport.Hermite.Fits.σpos
D 31-61 OAI.NumberTheory.ABC.Transport.Hermite.choose_parameters
D 63-96 OAI.NumberTheory.ABC.Transport.Hermite.leakage
D 98-112 OAI.NumberTheory.ABC.Transport.Hermite.Fits.good
D 114-124 OAI.NumberTheory.ABC.Transport.Hermite.established
```

### `vendor/OAI/NumberTheory/ABC/Transport/HermiteMatrix.lean`

```text
D 29-30 OAI.NumberTheory.ABC.Transport.Hermite.Slot
D 34-36 OAI.NumberTheory.ABC.Transport.Hermite.sample
D 38-41 OAI.NumberTheory.ABC.Transport.Hermite.fundamental
D 43-45 OAI.NumberTheory.ABC.Transport.Hermite.matrix
D 47-48 OAI.NumberTheory.ABC.Transport.Hermite.sample_apply
D 52-69 OAI.NumberTheory.ABC.Transport.Hermite.zero_of_sample_zero
D 71-76 OAI.NumberTheory.ABC.Transport.Hermite.matrix_map
D 78-82 OAI.NumberTheory.ABC.Transport.Hermite.slot_bound
D 84-91 OAI.NumberTheory.ABC.Transport.Hermite.fundamental_degree
D 93-99 OAI.NumberTheory.ABC.Transport.Hermite.fundamental_off
D 101-118 OAI.NumberTheory.ABC.Transport.Hermite.independent_triangle
D 120-122 OAI.NumberTheory.ABC.Transport.Hermite.sampleLT
D 124-127 OAI.NumberTheory.ABC.Transport.Hermite.ker_sampleLT
D 129-153 OAI.NumberTheory.ABC.Transport.Hermite.det_ne_zero
D 155-162 OAI.NumberTheory.ABC.Transport.Hermite.det_ne_zero_int
```

### `vendor/OAI/NumberTheory/ABC/Transport/HermiteSpec.lean`

```text
D 26-39 OAI.NumberTheory.ABC.Transport.Hermite.Spec
```

### `vendor/OAI/NumberTheory/ABC/Transport/Match.lean`

```text
D 25-30 OAI.NumberTheory.ABC.Transport.Match.symm
D 32-37 OAI.NumberTheory.ABC.Transport.Match.map
D 39-57 OAI.NumberTheory.ABC.Transport.Match.of_partial
```

### `vendor/OAI/NumberTheory/ABC/Transport/Matrix.lean`

```text
E 24-27 OAI.NumberTheory.ABC.Transport.discrepancy_apply
D 29-43 OAI.NumberTheory.ABC.Transport.discrepancy_mul
D 45-56 OAI.NumberTheory.ABC.Transport.discrepancy_blockDiagonal
D 67-68 OAI.NumberTheory.ABC.Transport.red_one
D 70-72 OAI.NumberTheory.ABC.Transport.red_mul
D 74-76 OAI.NumberTheory.ABC.Transport.red_blockDiagonal
D 84-85 OAI.NumberTheory.ABC.Transport.RowCost.mono
D 87-89 OAI.NumberTheory.ABC.Transport.RowCost.entry_le
D 91-93 OAI.NumberTheory.ABC.Transport.RowCost.one
D 95-98 OAI.NumberTheory.ABC.Transport.RowCost.submatrix
D 100-103 OAI.NumberTheory.ABC.Transport.RowCost.blockDiagonal
D 105-119 OAI.NumberTheory.ABC.Transport.RowCost.mul
```

### `vendor/OAI/NumberTheory/ABC/Transport/Ride.lean`

```text
D 27-30 OAI.NumberTheory.ABC.Transport.Trip.mono
D 32-36 OAI.NumberTheory.ABC.Transport.Trip.trans
D 38-41 OAI.NumberTheory.ABC.Transport.Trip.reindex
D 43-48 OAI.NumberTheory.ABC.Transport.Trip.of_match
D 50-57 OAI.NumberTheory.ABC.Transport.Trip.batch
D 63-65 OAI.NumberTheory.ABC.Transport.Ride.mono
D 67-68 OAI.NumberTheory.ABC.Transport.Ride.symm
D 70-75 OAI.NumberTheory.ABC.Transport.Ride.trans
D 77-80 OAI.NumberTheory.ABC.Transport.Ride.reindex₂
D 87-90 OAI.NumberTheory.ABC.Transport.Ride.of_match
D 92-94 OAI.NumberTheory.ABC.Transport.Ride.refl
D 96-100 OAI.NumberTheory.ABC.Transport.Ride.batch
D 110-113 OAI.NumberTheory.ABC.Transport.Trip.leftTranslate
D 115-118 OAI.NumberTheory.ABC.Transport.Ride.leftTranslate
```

### `vendor/OAI/NumberTheory/ABC/Transport/Shuttle.lean`

```text
D 23-43 OAI.NumberTheory.ABC.Transport.Routing OAI.NumberTheory.ABC.Transport.Routing.batch OAI.NumberTheory.ABC.Transport.Routing.casesOn OAI.NumberTheory.ABC.Transport.Routing.leftTranslate OAI.NumberTheory.ABC.Transport.Routing.mk OAI.NumberTheory.ABC.Transport.Routing.mk.noConfusion OAI.NumberTheory.ABC.Transport.Routing.mono OAI.NumberTheory.ABC.Transport.Routing.noConfusion OAI.NumberTheory.ABC.Transport.Routing.of_match OAI.NumberTheory.ABC.Transport.Routing.rec OAI.NumberTheory.ABC.Transport.Routing.recOn OAI.NumberTheory.ABC.Transport.Routing.reindex OAI.NumberTheory.ABC.Transport.Routing.ride OAI.NumberTheory.ABC.Transport.Routing.symm OAI.NumberTheory.ABC.Transport.Routing.trans
D 45-56 OAI.NumberTheory.ABC.Transport.Routing.plain
D 63-71 OAI.NumberTheory.ABC.Transport.Routing.Shuttle OAI.NumberTheory.ABC.Transport.Routing.Shuttle.casesOn OAI.NumberTheory.ABC.Transport.Routing.Shuttle.left OAI.NumberTheory.ABC.Transport.Routing.Shuttle.mk OAI.NumberTheory.ABC.Transport.Routing.Shuttle.pos OAI.NumberTheory.ABC.Transport.Routing.Shuttle.rec OAI.NumberTheory.ABC.Transport.Routing.Shuttle.recOn OAI.NumberTheory.ABC.Transport.Routing.Shuttle.ride OAI.NumberTheory.ABC.Transport.Routing.Shuttle.right
D 75-76 OAI.NumberTheory.ABC.Transport.Routing.refl
D 78-88 OAI.NumberTheory.ABC.Transport.Routing.pullback
D 94-104 OAI.NumberTheory.ABC.Transport.Routing.Shuttle.of_ride
D 120-121 OAI.NumberTheory.ABC.Transport.Routing.Shuttle.symm
D 123-125 OAI.NumberTheory.ABC.Transport.Routing.Shuttle.mono
D 127-129 OAI.NumberTheory.ABC.Transport.Routing.Shuttle.enlarge
D 131-138 OAI.NumberTheory.ABC.Transport.Routing.Shuttle.trans_same
D 140-145 OAI.NumberTheory.ABC.Transport.Routing.Shuttle.trans
D 151-157 OAI.NumberTheory.ABC.Transport.Routing.Shuttle.leftTranslate
D 168-171 OAI.NumberTheory.ABC.Transport.Shuttle.toRouting
D 173-177 OAI.NumberTheory.ABC.Transport.Routing.Shuttle.toShuttle
D 189-193 OAI.NumberTheory.ABC.Transport.Shuttle.of_ride
D 195-198 OAI.NumberTheory.ABC.Transport.Shuttle.of_ride_self
D 200-203 OAI.NumberTheory.ABC.Transport.Shuttle.of_match
D 205-207 OAI.NumberTheory.ABC.Transport.Shuttle.refl
D 209-210 OAI.NumberTheory.ABC.Transport.Shuttle.symm
D 212-214 OAI.NumberTheory.ABC.Transport.Shuttle.mono
D 216-218 OAI.NumberTheory.ABC.Transport.Shuttle.enlarge
D 220-224 OAI.NumberTheory.ABC.Transport.Shuttle.trans_same
D 226-230 OAI.NumberTheory.ABC.Transport.Shuttle.trans
D 236-240 OAI.NumberTheory.ABC.Transport.Shuttle.leftTranslate
```

### `vendor/OAI/NumberTheory/ABC/Witt/Basic.lean`

```text
D 31-34 OAI.NumberTheory.ABC.Witt.W.single
D 36-37 OAI.NumberTheory.ABC.Witt.W.slot_single
D 46-53 OAI.NumberTheory.ABC.Witt.W.teich_pow_isPoly
D 55-62 OAI.NumberTheory.ABC.Witt.W.frob_teich
D 64-68 OAI.NumberTheory.ABC.Witt.W.iterate_frob_teich
D 70-82 OAI.NumberTheory.ABC.Witt.W.single_eq_full
D 88-90 OAI.NumberTheory.ABC.Witt.W.ofFull_full
D 92-103 OAI.NumberTheory.ABC.Witt.W.slot_add_of_disjoint
D 105-120 OAI.NumberTheory.ABC.Witt.W.slot_sum_single
D 122-124 OAI.NumberTheory.ABC.Witt.W.sum_single
D 131-136 OAI.NumberTheory.ABC.Witt.W.teich_mul_single
D 138-143 OAI.NumberTheory.ABC.Witt.W.slot_teich_mul
D 145-150 OAI.NumberTheory.ABC.Witt.W.single_mul_single
D 156-158 OAI.NumberTheory.ABC.Witt.W.ideal
D 160-170 OAI.NumberTheory.ABC.Witt.W.mem_ideal
D 172-176 OAI.NumberTheory.ABC.Witt.W.starts_one_iff
D 179-179 OAI.NumberTheory.ABC.Witt.W.starts_zero
D 183-184 OAI.NumberTheory.ABC.Witt.W.Starts.zero
D 187-188 OAI.NumberTheory.ABC.Witt.W.Starts.mono
D 190-193 OAI.NumberTheory.ABC.Witt.W.Starts.eq_zero
D 195-196 OAI.NumberTheory.ABC.Witt.W.Starts.add
D 204-206 OAI.NumberTheory.ABC.Witt.W.Starts.sum
D 208-209 OAI.NumberTheory.ABC.Witt.W.Starts.mul_right
D 212-226 OAI.NumberTheory.ABC.Witt.W.Starts.iff_v
D 228-232 OAI.NumberTheory.ABC.Witt.W.Starts.mul
D 234-237 OAI.NumberTheory.ABC.Witt.W.Starts.pow
D 240-247 OAI.NumberTheory.ABC.Witt.W.Starts.slot_add
D 257-273 OAI.NumberTheory.ABC.Witt.W.slot_add_of_starts
D 278-279 OAI.NumberTheory.ABC.Witt.W.pow_s_eq_zero
D 290-291 OAI.NumberTheory.ABC.Witt.W.base_teich
D 293-298 OAI.NumberTheory.ABC.Witt.W.isUnit_iff
D 300-315 OAI.NumberTheory.ABC.Witt.W.slot_p_mul
D 317-331 OAI.NumberTheory.ABC.Witt.W.p_dvd_iff
```

### `vendor/OAI/NumberTheory/ABC/Witt/Bounds.lean`

```text
D 25-26 OAI.NumberTheory.ABC.Witt.wt_nonneg
D 31-32 OAI.NumberTheory.ABC.Witt.one_le_wt
D 37-39 OAI.NumberTheory.ABC.Witt.scaledWt_nonneg
D 52-54 OAI.NumberTheory.ABC.Witt.WDeg.wx
D 56-59 OAI.NumberTheory.ABC.Witt.Deg.waeval
D 61-64 OAI.NumberTheory.ABC.Witt.Deg.waeval_scaled
D 66-69 OAI.NumberTheory.ABC.Witt.Deg.waeval_wt
D 75-77 OAI.NumberTheory.ABC.Witt.WLow.wx
D 79-82 OAI.NumberTheory.ABC.Witt.Low.waeval
D 84-87 OAI.NumberTheory.ABC.Witt.Low.waeval_scaled
D 89-92 OAI.NumberTheory.ABC.Witt.Low.waeval_wt
D 94-97 OAI.NumberTheory.ABC.Witt.High.waeval
D 99-102 OAI.NumberTheory.ABC.Witt.High.waeval_scaled
D 104-107 OAI.NumberTheory.ABC.Witt.High.waeval_wt
D 109-111 OAI.NumberTheory.ABC.Witt.WHomog.wx_scaled
D 113-115 OAI.NumberTheory.ABC.Witt.WHomog.wx
D 117-120 OAI.NumberTheory.ABC.Witt.Homog.waeval
D 122-125 OAI.NumberTheory.ABC.Witt.Homog.waeval_scaled
D 127-130 OAI.NumberTheory.ABC.Witt.Homog.waeval_wt
D 132-134 OAI.NumberTheory.ABC.Witt.WEnergy.wx
D 136-139 OAI.NumberTheory.ABC.Witt.Deg.waeval_energy
D 147-149 OAI.NumberTheory.ABC.Witt.Deg.shift
```

### `vendor/OAI/NumberTheory/ABC/Witt/Defs.lean`

```text
D 29-31 OAI.NumberTheory.ABC.Witt.WP
D 35-36 OAI.NumberTheory.ABC.Witt.wt
D 38-40 OAI.NumberTheory.ABC.Witt.scaledWt
D 42-44 OAI.NumberTheory.ABC.Witt.energy
D 46-48 OAI.NumberTheory.ABC.Witt.waeval
D 50-52 OAI.NumberTheory.ABC.Witt.wx
D 54-56 OAI.NumberTheory.ABC.Witt.WDeg
D 58-60 OAI.NumberTheory.ABC.Witt.WLow
D 62-64 OAI.NumberTheory.ABC.Witt.WHomog
D 66-69 OAI.NumberTheory.ABC.Witt.WEnergy
D 73-75 OAI.NumberTheory.ABC.Witt.shift
D 77-79 OAI.NumberTheory.ABC.Witt.Jet
D 82-84 OAI.NumberTheory.ABC.Witt.coadd
D 87-89 OAI.NumberTheory.ABC.Witt.invDeriv
D 91-93 OAI.NumberTheory.ABC.Witt.expandW
```

### `vendor/OAI/NumberTheory/ABC/Witt/Determinant.lean`

```text
D 25-27 OAI.NumberTheory.ABC.Witt.Deg.det
D 29-31 OAI.NumberTheory.ABC.Witt.Low.det
D 33-40 OAI.NumberTheory.ABC.Witt.Low.det_col
D 47-51 OAI.NumberTheory.ABC.Witt.smul_mem_support_frobenius
D 53-57 OAI.NumberTheory.ABC.Witt.Deg.of_frobenius
D 59-63 OAI.NumberTheory.ABC.Witt.Low.of_frobenius
D 67-73 OAI.NumberTheory.ABC.Witt.Deg.le_of_mem_vars
D 75-93 OAI.NumberTheory.ABC.Witt.Deg.exists_base
```

### `vendor/OAI/NumberTheory/ABC/Witt/Energy.lean`

```text
D 24-31 OAI.NumberTheory.ABC.Witt.WEnergy.trunc
D 33-35 OAI.NumberTheory.ABC.Witt.WEnergy.of_trunc
D 37-39 OAI.NumberTheory.ABC.Witt.WEnergy.add
D 49-50 OAI.NumberTheory.ABC.Witt.WEnergy.of_deg_zero
D 52-53 OAI.NumberTheory.ABC.Witt.WEnergy.zero
D 55-56 OAI.NumberTheory.ABC.Witt.WEnergy.map_C
D 63-64 OAI.NumberTheory.ABC.Witt.WEnergy.sum
D 67-72 OAI.NumberTheory.ABC.Witt.WEnergy.single
D 76-94 OAI.NumberTheory.ABC.Witt.WEnergy.mul
```

### `vendor/OAI/NumberTheory/ABC/Witt/Eval.lean`

```text
D 29-30 OAI.NumberTheory.ABC.Witt.slot_wx
D 32-33 OAI.NumberTheory.ABC.Witt.waeval_wx
D 38-40 OAI.NumberTheory.ABC.Witt.waeval_X
D 42-44 OAI.NumberTheory.ABC.Witt.waeval_C
D 46-49 OAI.NumberTheory.ABC.Witt.waeval_monomial
D 51-52 OAI.NumberTheory.ABC.Witt.waeval_congr
D 58-60 OAI.NumberTheory.ABC.Witt.waeval_zero
D 85-87 OAI.NumberTheory.ABC.Witt.W.base_map
D 89-94 OAI.NumberTheory.ABC.Witt.W.map_teich
D 96-101 OAI.NumberTheory.ABC.Witt.W.algHom_map_C
D 105-106 OAI.NumberTheory.ABC.Witt.map_waeval_wx
D 116-119 OAI.NumberTheory.ABC.Witt.algHom_waeval
D 121-127 OAI.NumberTheory.ABC.Witt.ringHom_waeval
D 133-135 OAI.NumberTheory.ABC.Witt.map_waeval
D 138-140 OAI.NumberTheory.ABC.Witt.algHom_eq_waeval
D 151-152 OAI.NumberTheory.ABC.Witt.shift_C
D 154-155 OAI.NumberTheory.ABC.Witt.shift_X
D 157-158 OAI.NumberTheory.ABC.Witt.map_shift_wx
D 160-161 OAI.NumberTheory.ABC.Witt.shift_zero
D 163-167 OAI.NumberTheory.ABC.Witt.algHom_shift
D 169-173 OAI.NumberTheory.ABC.Witt.waeval_shift
D 175-177 OAI.NumberTheory.ABC.Witt.waeval_shift_self
D 179-183 OAI.NumberTheory.ABC.Witt.shift_shift
D 188-189 OAI.NumberTheory.ABC.Witt.shift_shift_neg
D 194-196 OAI.NumberTheory.ABC.Witt.constantCoeff_shift
D 204-205 OAI.NumberTheory.ABC.Witt.expandW_C
D 207-208 OAI.NumberTheory.ABC.Witt.expandW_X
D 210-216 OAI.NumberTheory.ABC.Witt.map_algHom_expandW
D 218-221 OAI.NumberTheory.ABC.Witt.map_waeval_expandW
D 236-237 OAI.NumberTheory.ABC.Witt.base_wx
D 239-244 OAI.NumberTheory.ABC.Witt.base_expandW
```

### `vendor/OAI/NumberTheory/ABC/Witt/Expand.lean`

```text
D 30-38 OAI.NumberTheory.ABC.Witt.expandW_monomial_scaled
D 43-46 OAI.NumberTheory.ABC.Witt.Deg.expandW_scaled
D 58-59 OAI.NumberTheory.ABC.Witt.scaledWt_one
D 61-63 OAI.NumberTheory.ABC.Witt.Deg.expandW
D 75-80 OAI.NumberTheory.ABC.Witt.WEnergy.expandW
D 83-91 OAI.NumberTheory.ABC.Witt.Deg.to_energy
D 95-114 OAI.NumberTheory.ABC.Witt.WLow.expandW_shift_sub
D 116-119 OAI.NumberTheory.ABC.Witt.WLow.expandW_shift
D 124-130 OAI.NumberTheory.ABC.Witt.shift_waeval_centered
D 138-145 OAI.NumberTheory.ABC.Witt.Jet.expandW
```

### `vendor/OAI/NumberTheory/ABC/Witt/JetBasic.lean`

```text
D 24-24 OAI.NumberTheory.ABC.Witt.Jet.high
D 26-27 OAI.NumberTheory.ABC.Witt.Jet.mono
D 29-30 OAI.NumberTheory.ABC.Witt.Jet.refl
D 32-35 OAI.NumberTheory.ABC.Witt.Jet.coeff
D 37-41 OAI.NumberTheory.ABC.Witt.Jet.iff_coeff
D 48-49 OAI.NumberTheory.ABC.Witt.Jet.symm
D 51-52 OAI.NumberTheory.ABC.Witt.Jet.trans
D 54-54 OAI.NumberTheory.ABC.Witt.Jet.of_eq
D 56-59 OAI.NumberTheory.ABC.Witt.Jet.add
D 61-62 OAI.NumberTheory.ABC.Witt.Jet.neg
D 64-66 OAI.NumberTheory.ABC.Witt.Jet.sub
D 68-69 OAI.NumberTheory.ABC.Witt.Jet.sub_zero_iff
D 71-74 OAI.NumberTheory.ABC.Witt.Jet.mul_left
D 76-79 OAI.NumberTheory.ABC.Witt.Jet.mul_right
D 81-83 OAI.NumberTheory.ABC.Witt.Jet.mul
D 97-101 OAI.NumberTheory.ABC.Witt.Jet.sum
```

### `vendor/OAI/NumberTheory/ABC/Witt/JetInverse.lean`

```text
D 23-29 OAI.NumberTheory.ABC.Witt.exists_jet_rep
D 33-43 OAI.NumberTheory.ABC.Witt.jet_pow_zero
D 45-56 OAI.NumberTheory.ABC.Witt.exists_jet_inverse
```

### `vendor/OAI/NumberTheory/ABC/Witt/Ops.lean`

```text
D 39-48 OAI.NumberTheory.ABC.Witt.single_rees
D 50-61 OAI.NumberTheory.ABC.Witt.rees
D 65-70 OAI.NumberTheory.ABC.Witt.mem_witt_subring
D 72-80 OAI.NumberTheory.ABC.Witt.wdeg_iff_rees
D 82-87 OAI.NumberTheory.ABC.Witt.WDeg.add
D 89-92 OAI.NumberTheory.ABC.Witt.WDeg.neg
D 94-101 OAI.NumberTheory.ABC.Witt.WDeg.mul
D 107-108 OAI.NumberTheory.ABC.Witt.wlow_iff_wdeg_neg
D 110-110 OAI.NumberTheory.ABC.Witt.WHomog.deg
D 112-112 OAI.NumberTheory.ABC.Witt.WHomog.low
D 114-115 OAI.NumberTheory.ABC.Witt.WHomog.of
D 117-118 OAI.NumberTheory.ABC.Witt.WDeg.mono
D 120-121 OAI.NumberTheory.ABC.Witt.WLow.mono
D 123-126 OAI.NumberTheory.ABC.Witt.WLow.any
D 130-132 OAI.NumberTheory.ABC.Witt.WLow.add
D 138-141 OAI.NumberTheory.ABC.Witt.WLow.mul
D 143-144 OAI.NumberTheory.ABC.Witt.WHomog.add
D 149-150 OAI.NumberTheory.ABC.Witt.WHomog.mul
D 156-165 OAI.NumberTheory.ABC.Witt.prod_aux
D 167-168 OAI.NumberTheory.ABC.Witt.WDeg.zero
D 170-171 OAI.NumberTheory.ABC.Witt.WDeg.sub
D 173-174 OAI.NumberTheory.ABC.Witt.WDeg.sum
D 176-177 OAI.NumberTheory.ABC.Witt.WDeg.map_C
D 179-181 OAI.NumberTheory.ABC.Witt.WDeg.one
D 183-185 OAI.NumberTheory.ABC.Witt.WDeg.prod
D 187-188 OAI.NumberTheory.ABC.Witt.WDeg.pow
D 190-191 OAI.NumberTheory.ABC.Witt.WLow.zero
D 196-197 OAI.NumberTheory.ABC.Witt.WLow.sum
D 199-200 OAI.NumberTheory.ABC.Witt.WLow.map_C
D 213-214 OAI.NumberTheory.ABC.Witt.WHomog.zero
D 219-220 OAI.NumberTheory.ABC.Witt.WHomog.sum
D 222-223 OAI.NumberTheory.ABC.Witt.WHomog.map_C
D 225-227 OAI.NumberTheory.ABC.Witt.WHomog.one
D 229-231 OAI.NumberTheory.ABC.Witt.WHomog.prod
D 233-234 OAI.NumberTheory.ABC.Witt.WHomog.pow
D 236-241 OAI.NumberTheory.ABC.Witt.WDeg.teich
D 244-245 OAI.NumberTheory.ABC.Witt.WDeg.slot_zero
D 257-262 OAI.NumberTheory.ABC.Witt.WLow.teich
```

### `vendor/OAI/NumberTheory/ABC/Witt/Translate.lean`

```text
D 28-30 OAI.NumberTheory.ABC.Witt.invSupport
D 33-34 OAI.NumberTheory.ABC.Witt.mem_invSupport_iff
D 36-37 OAI.NumberTheory.ABC.Witt.invDeriv_apply
D 39-42 OAI.NumberTheory.ABC.Witt.invDeriv_mul
D 44-46 OAI.NumberTheory.ABC.Witt.coeff_invDeriv
D 48-54 OAI.NumberTheory.ABC.Witt.swap_coadd
D 56-59 OAI.NumberTheory.ABC.Witt.coeff_invDeriv_comm
D 61-67 OAI.NumberTheory.ABC.Witt.map_coadd
D 69-73 OAI.NumberTheory.ABC.Witt.map_invDeriv
D 75-77 OAI.NumberTheory.ABC.Witt.invDeriv_C
D 87-94 OAI.NumberTheory.ABC.Witt.aeval_coadd
D 96-102 OAI.NumberTheory.ABC.Witt.waeval_add
D 104-111 OAI.NumberTheory.ABC.Witt.waeval_add_of_subset
D 113-123 OAI.NumberTheory.ABC.Witt.waeval_invDeriv_self
D 125-130 OAI.NumberTheory.ABC.Witt.waeval_invDeriv
D 132-136 OAI.NumberTheory.ABC.Witt.algHom_invDeriv
D 142-144 OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv
D 146-148 OAI.NumberTheory.ABC.Witt.invDeriv_zero
D 151-156 OAI.NumberTheory.ABC.Witt.shift_invDeriv
D 158-167 OAI.NumberTheory.ABC.Witt.invDeriv_comm
```

### `vendor/OAI/NumberTheory/ABC/Witt/TranslateBounds.lean`

```text
D 24-25 OAI.NumberTheory.ABC.Witt.scaledWt_one
E 30-30 OAI.NumberTheory.ABC.Witt._aux_OAI_NumberTheory_ABC_Witt_TranslateBounds___macroRules__private_OAI_NumberTheory_ABC_Witt_TranslateBounds_0_OAI_NumberTheory_ABC_Witt_termW_1 OAI.NumberTheory.ABC.Witt._aux_OAI_NumberTheory_ABC_Witt_TranslateBounds___unexpand_OAI_NumberTheory_ABC_Witt_scaledWt_1 OAI.NumberTheory.ABC.Witt.termW
D 32-36 OAI.NumberTheory.ABC.Witt.coadd_aux
D 38-40 OAI.NumberTheory.ABC.Witt.Deg.coadd_scaled
D 42-44 OAI.NumberTheory.ABC.Witt.Low.coadd_scaled
D 46-48 OAI.NumberTheory.ABC.Witt.High.coadd_scaled
D 50-52 OAI.NumberTheory.ABC.Witt.Homog.coadd_scaled
D 54-56 OAI.NumberTheory.ABC.Witt.Deg.invDeriv_scaled
D 58-60 OAI.NumberTheory.ABC.Witt.Low.invDeriv_scaled
D 62-64 OAI.NumberTheory.ABC.Witt.High.invDeriv_scaled
D 66-68 OAI.NumberTheory.ABC.Witt.Homog.invDeriv_scaled
D 72-75 OAI.NumberTheory.ABC.Witt.Deg.invDeriv
D 77-80 OAI.NumberTheory.ABC.Witt.Low.invDeriv
D 82-85 OAI.NumberTheory.ABC.Witt.High.invDeriv
D 92-96 OAI.NumberTheory.ABC.Witt.Jet.invDeriv
```

### `vendor/OAI/NumberTheory/ABC/Witt/Vec.lean`

```text
D 23-25 OAI.NumberTheory.ABC.Witt.W OAI.NumberTheory.ABC.Witt.W.casesOn OAI.NumberTheory.ABC.Witt.W.mk OAI.NumberTheory.ABC.Witt.W.mk.noConfusion OAI.NumberTheory.ABC.Witt.W.noConfusion OAI.NumberTheory.ABC.Witt.W.rec OAI.NumberTheory.ABC.Witt.W.recOn OAI.NumberTheory.ABC.Witt.W.slot
D 31-32 OAI.NumberTheory.ABC.Witt.W.ext OAI.NumberTheory.ABC.Witt.W.ext_iff
D 38-40 OAI.NumberTheory.ABC.Witt.W.mathEquiv
D 44-49 OAI.NumberTheory.ABC.Witt.W.setup
D 51-51 OAI.NumberTheory.ABC.Witt.W.instCommRing
D 53-57 OAI.NumberTheory.ABC.Witt.W.mathRingEquiv
D 59-61 OAI.NumberTheory.ABC.Witt.W.ofFull
D 63-64 OAI.NumberTheory.ABC.Witt.W.slot_ofFull
D 66-67 OAI.NumberTheory.ABC.Witt.W.ofFull_surjective
D 70-81 OAI.NumberTheory.ABC.Witt.W.ofDesc
D 83-87 OAI.NumberTheory.ABC.Witt.W.map
D 89-91 OAI.NumberTheory.ABC.Witt.W.base
D 94-97 OAI.NumberTheory.ABC.Witt.W.teich
D 99-101 OAI.NumberTheory.ABC.Witt.W.trunc
D 103-105 OAI.NumberTheory.ABC.Witt.W.Starts
D 107-108 OAI.NumberTheory.ABC.Witt.W.slot_zero
D 110-112 OAI.NumberTheory.ABC.Witt.W.slot_map
D 114-114 OAI.NumberTheory.ABC.Witt.W.base_apply
D 116-119 OAI.NumberTheory.ABC.Witt.W.slot_teich
D 121-122 OAI.NumberTheory.ABC.Witt.W.slot_trunc
```

### `vendor/OAI/NumberTheory/ABC/Witt/Weight.lean`

```text
D 22-24 OAI.NumberTheory.ABC.Witt.OnSupp
D 26-28 OAI.NumberTheory.ABC.Witt.Deg
D 30-32 OAI.NumberTheory.ABC.Witt.Low
D 34-36 OAI.NumberTheory.ABC.Witt.High
D 38-40 OAI.NumberTheory.ABC.Witt.Homog
D 43-45 OAI.NumberTheory.ABC.Witt.coeffL
D 48-54 OAI.NumberTheory.ABC.Witt.keep
```

### `vendor/OAI/NumberTheory/ABC/Witt/WeightsBasic.lean`

```text
D 15-15 OAI.NumberTheory.ABC.Witt.Deg.zero
D 17-18 OAI.NumberTheory.ABC.Witt.Deg.add
D 20-21 OAI.NumberTheory.ABC.Witt.Deg.neg
D 23-24 OAI.NumberTheory.ABC.Witt.Deg.sub
D 26-27 OAI.NumberTheory.ABC.Witt.Deg.sum
D 29-30 OAI.NumberTheory.ABC.Witt.Deg.smul
D 32-32 OAI.NumberTheory.ABC.Witt.Deg.C_mul
D 34-34 OAI.NumberTheory.ABC.Witt.Deg.map
D 39-40 OAI.NumberTheory.ABC.Witt.Deg.monomial
D 42-43 OAI.NumberTheory.ABC.Witt.Deg.C
D 45-45 OAI.NumberTheory.ABC.Witt.Deg.one
D 47-48 OAI.NumberTheory.ABC.Witt.Deg.X
D 50-52 OAI.NumberTheory.ABC.Witt.Deg.coeff_eq_zero
D 58-59 OAI.NumberTheory.ABC.Witt.Deg.mul
D 66-70 OAI.NumberTheory.ABC.Witt.Deg.scaled
D 72-77 OAI.NumberTheory.ABC.Witt.Deg.pow
D 79-86 OAI.NumberTheory.ABC.Witt.Deg.prod
D 88-89 OAI.NumberTheory.ABC.Witt.Deg.mono
D 91-92 OAI.NumberTheory.ABC.Witt.Deg.mono_weight
D 96-96 OAI.NumberTheory.ABC.Witt.Low.zero
D 104-105 OAI.NumberTheory.ABC.Witt.Low.sub
D 107-108 OAI.NumberTheory.ABC.Witt.Low.sum
D 110-111 OAI.NumberTheory.ABC.Witt.Low.smul
D 120-121 OAI.NumberTheory.ABC.Witt.Low.monomial
D 123-124 OAI.NumberTheory.ABC.Witt.Low.C
D 126-126 OAI.NumberTheory.ABC.Witt.Low.one
D 128-129 OAI.NumberTheory.ABC.Witt.Low.X
D 131-133 OAI.NumberTheory.ABC.Witt.Low.coeff_eq_zero
D 135-137 OAI.NumberTheory.ABC.Witt.Low.constantCoeff_eq_zero
D 139-140 OAI.NumberTheory.ABC.Witt.Low.mul
D 153-158 OAI.NumberTheory.ABC.Witt.Low.pow
D 160-167 OAI.NumberTheory.ABC.Witt.Low.prod
D 169-170 OAI.NumberTheory.ABC.Witt.Low.mono
D 177-177 OAI.NumberTheory.ABC.Witt.High.zero
D 179-180 OAI.NumberTheory.ABC.Witt.High.add
D 188-189 OAI.NumberTheory.ABC.Witt.High.sum
D 212-214 OAI.NumberTheory.ABC.Witt.High.coeff_eq_zero
D 234-235 OAI.NumberTheory.ABC.Witt.High.mono
D 242-242 OAI.NumberTheory.ABC.Witt.Homog.zero
D 244-245 OAI.NumberTheory.ABC.Witt.Homog.add
D 256-257 OAI.NumberTheory.ABC.Witt.Homog.smul
D 266-267 OAI.NumberTheory.ABC.Witt.Homog.monomial
D 269-270 OAI.NumberTheory.ABC.Witt.Homog.C
D 272-272 OAI.NumberTheory.ABC.Witt.Homog.one
D 274-275 OAI.NumberTheory.ABC.Witt.Homog.X
D 277-279 OAI.NumberTheory.ABC.Witt.Homog.coeff_eq_zero
D 281-283 OAI.NumberTheory.ABC.Witt.Homog.constantCoeff_eq_zero
D 285-286 OAI.NumberTheory.ABC.Witt.Homog.mul
D 299-304 OAI.NumberTheory.ABC.Witt.Homog.pow
D 317-318 OAI.NumberTheory.ABC.Witt.Homog.deg
D 320-321 OAI.NumberTheory.ABC.Witt.Homog.low
D 323-324 OAI.NumberTheory.ABC.Witt.Homog.of
D 329-330 OAI.NumberTheory.ABC.Witt.Low.high
D 332-335 OAI.NumberTheory.ABC.Witt.High.eq_zero
D 337-338 OAI.NumberTheory.ABC.Witt.Low.any
D 340-341 OAI.NumberTheory.ABC.Witt.High.mul_low
D 347-349 OAI.NumberTheory.ABC.Witt.High.mul_right
D 351-353 OAI.NumberTheory.ABC.Witt.High.mul_left
D 382-384 OAI.NumberTheory.ABC.Witt.deg_one_nat_iff
D 386-387 OAI.NumberTheory.ABC.Witt.Deg.total
```

### `vendor/OAI/NumberTheory/ABC/Witt/WeightsCoeffL.lean`

```text
D 27-31 OAI.NumberTheory.ABC.Witt.weight_sumElim
D 46-48 OAI.NumberTheory.ABC.Witt.mem_support_coeffL
D 90-94 OAI.NumberTheory.ABC.Witt.Deg.coeffL
D 105-109 OAI.NumberTheory.ABC.Witt.Low.coeffL
D 120-124 OAI.NumberTheory.ABC.Witt.High.coeffL
D 135-139 OAI.NumberTheory.ABC.Witt.Homog.coeffL
```

### `vendor/OAI/NumberTheory/ABC/Witt/WeightsSubst.lean`

```text
D 31-36 OAI.NumberTheory.ABC.Witt.Deg.finsuppPow
D 38-45 OAI.NumberTheory.ABC.Witt.Deg.subst_of_coeff
D 47-52 OAI.NumberTheory.ABC.Witt.Deg.subst
D 54-59 OAI.NumberTheory.ABC.Witt.Low.finsuppPow
D 61-68 OAI.NumberTheory.ABC.Witt.Low.subst_of_coeff
D 70-75 OAI.NumberTheory.ABC.Witt.Low.subst
D 77-84 OAI.NumberTheory.ABC.Witt.High.subst_of_coeff
D 86-91 OAI.NumberTheory.ABC.Witt.High.subst
D 93-98 OAI.NumberTheory.ABC.Witt.Homog.subst_of_coeff
D 100-106 OAI.NumberTheory.ABC.Witt.Homog.subst
D 119-125 OAI.NumberTheory.ABC.Witt.Deg.aeval
D 127-131 OAI.NumberTheory.ABC.Witt.Deg.rename
D 140-146 OAI.NumberTheory.ABC.Witt.Low.aeval
D 148-152 OAI.NumberTheory.ABC.Witt.Low.rename
D 161-167 OAI.NumberTheory.ABC.Witt.High.aeval
D 182-188 OAI.NumberTheory.ABC.Witt.Homog.aeval
```

### `vendor/OAI/NumberTheory/ABC/Witt/WeightsSupport.lean`

```text
D 44-45 OAI.NumberTheory.ABC.Witt.weight_nonneg
D 47-48 OAI.NumberTheory.ABC.Witt.weight_mono
D 50-55 OAI.NumberTheory.ABC.Witt.weight_monotone
D 57-60 OAI.NumberTheory.ABC.Witt.nsmul_le_weight
D 64-66 OAI.NumberTheory.ABC.Witt.weight_neg
D 72-74 OAI.NumberTheory.ABC.Witt.weight_natCast
D 76-78 OAI.NumberTheory.ABC.Witt.weight_smul
D 80-82 OAI.NumberTheory.ABC.Witt.weight_one
D 89-98 OAI.NumberTheory.ABC.Witt.finite_weight_le
D 103-106 OAI.NumberTheory.ABC.Witt.coeff_keep
D 108-111 OAI.NumberTheory.ABC.Witt.mem_support_keep
D 113-115 OAI.NumberTheory.ABC.Witt.onSupp_keep
D 126-127 OAI.NumberTheory.ABC.Witt.OnSupp.zero
D 129-130 OAI.NumberTheory.ABC.Witt.OnSupp.add
D 132-134 OAI.NumberTheory.ABC.Witt.OnSupp.sum
D 136-137 OAI.NumberTheory.ABC.Witt.OnSupp.neg
D 139-141 OAI.NumberTheory.ABC.Witt.OnSupp.sub
D 143-145 OAI.NumberTheory.ABC.Witt.OnSupp.smul
D 147-148 OAI.NumberTheory.ABC.Witt.OnSupp.C_mul
D 150-151 OAI.NumberTheory.ABC.Witt.OnSupp.map
D 156-157 OAI.NumberTheory.ABC.Witt.OnSupp.monomial
D 159-165 OAI.NumberTheory.ABC.Witt.OnSupp.mul
D 167-169 OAI.NumberTheory.ABC.Witt.OnSupp.coeff_eq_zero
```

### `vendor/OAI/NumberTheory/ABC/Zero/Difference.lean`

```text
D 21-34 OAI.NumberTheory.ABC.Zero.iterate_diff_p
D 36-71 OAI.NumberTheory.ABC.Zero.iterate_diff_coeff
D 73-93 OAI.NumberTheory.ABC.Zero.iterate_infinitesimal
```

### `vendor/OAI/NumberTheory/ABC/Zero/Eliminate.lean`

```text
D 32-36 OAI.NumberTheory.ABC.Zero.Good OAI.NumberTheory.ABC.Zero.Good.casesOn OAI.NumberTheory.ABC.Zero.Good.deg OAI.NumberTheory.ABC.Zero.Good.low OAI.NumberTheory.ABC.Zero.Good.mk OAI.NumberTheory.ABC.Zero.Good.ne OAI.NumberTheory.ABC.Zero.Good.rec OAI.NumberTheory.ABC.Zero.Good.recOn
D 38-40 OAI.NumberTheory.ABC.Zero.Good.mono
D 42-44 OAI.NumberTheory.ABC.Zero.Good.pow
D 46-52 OAI.NumberTheory.ABC.Zero.Good.root
E 54-54 OAI.NumberTheory.ABC.Zero.«_aux_OAI_NumberTheory_ABC_Zero_Eliminate___macroRules__private_OAI_NumberTheory_ABC_Zero_Eliminate_0_OAI_NumberTheory_ABC_Zero_termP[_]_1» OAI.NumberTheory.ABC.Zero.«termP[_]»
D 59-66 OAI.NumberTheory.ABC.Zero.degD
D 68-70 OAI.NumberTheory.ABC.Zero.degD'
D 72-79 OAI.NumberTheory.ABC.Zero.lowD
D 81-84 OAI.NumberTheory.ABC.Zero.preserve
D 86-98 OAI.NumberTheory.ABC.Zero.lastD
D 100-106 OAI.NumberTheory.ABC.Zero.vanishD
D 112-139 OAI.NumberTheory.ABC.Zero.eliminate
D 141-146 OAI.NumberTheory.ABC.Zero.double_le_jump
D 148-167 OAI.NumberTheory.ABC.Zero.eliminate_set
E 169-169 OAI.NumberTheory.ABC.Zero._aux_OAI_NumberTheory_ABC_Zero_Eliminate___macroRules__private_OAI_NumberTheory_ABC_Zero_Eliminate_0_OAI_NumberTheory_ABC_Zero_termB_1 OAI.NumberTheory.ABC.Zero._aux_OAI_NumberTheory_ABC_Zero_Eliminate___unexpand_Fintype_card_1 OAI.NumberTheory.ABC.Zero.termB
D 171-172 OAI.NumberTheory.ABC.Zero.double_iterate_le_rise
D 174-192 OAI.NumberTheory.ABC.Zero.eliminate_all
D 196-221 OAI.NumberTheory.ABC.Zero.kill_base
D 223-232 OAI.NumberTheory.ABC.Zero.descend
```

### `vendor/OAI/NumberTheory/ABC/Zero/Main.lean`

```text
D 88-93 OAI.NumberTheory.ABC.Zero.le_jump_iter
D 95-101 OAI.NumberTheory.ABC.Zero.le_rise_iter
D 103-124 OAI.NumberTheory.ABC.Zero.project
D 126-132 OAI.NumberTheory.ABC.Zero.projection
```

### `vendor/OAI/NumberTheory/ABC/Zero/Root.lean`

```text
E 23-23 OAI.NumberTheory.ABC.Zero._aux_OAI_NumberTheory_ABC_Zero_Root___macroRules__private_OAI_NumberTheory_ABC_Zero_Root_0_OAI_NumberTheory_ABC_Zero_termR_1 OAI.NumberTheory.ABC.Zero._aux_OAI_NumberTheory_ABC_Zero_Root___unexpand_MvPolynomial_1 OAI.NumberTheory.ABC.Zero.termR
D 25-52 OAI.NumberTheory.ABC.Zero.root_of_pderiv
D 54-90 OAI.NumberTheory.ABC.Zero.root_of_frame
```

### `vendor/OAI/NumberTheory/ABC/Zero/Statement.lean`

```text
D 24-25 OAI.NumberTheory.ABC.Zero.jump
D 27-28 OAI.NumberTheory.ABC.Zero.rise
D 30-40 OAI.NumberTheory.ABC.Zero.Projection
```

### `vendor/OAI/NumberTheory/ABC/Zero/Tangent.lean`

```text
D 26-33 OAI.NumberTheory.ABC.Zero.D
D 36-37 OAI.NumberTheory.ABC.Zero.D_apply
D 40-42 OAI.NumberTheory.ABC.Zero.commute_D
D 47-48 OAI.NumberTheory.ABC.Zero.pulse
E 51-52 OAI.NumberTheory.ABC.Zero.slot_pulse
D 54-63 OAI.NumberTheory.ABC.Zero.pulse_p
D 65-95 OAI.NumberTheory.ABC.Zero.pulse_step
D 101-116 OAI.NumberTheory.ABC.Zero.iterate_D
D 120-129 OAI.NumberTheory.ABC.Zero.iterate_D_base
D 131-144 OAI.NumberTheory.ABC.Zero.root_of_D
```

### `vendor/OAI/NumberTheory/ABC/Zero/Wronskian.lean`

```text
D 25-70 OAI.NumberTheory.ABC.Zero.wronskian_kernel
D 72-77 OAI.NumberTheory.ABC.Zero.killed_det
D 79-129 OAI.NumberTheory.ABC.Zero.wronskian_kill
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Arch.lean`

```text
D 26-26 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.archEu_nonneg
D 28-28 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.archEu_zero
D 30-31 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.archEu_neg
D 33-34 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.archEu_unit
D 36-39 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.archEu_mk
D 41-46 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.archEu_pos
D 48-55 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.archEu_sum_le
D 57-62 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.archEu_smul
D 64-71 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.archEu_tmul
D 73-79 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.archEu_tpi
D 81-82 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.archEu_tpow
D 88-88 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.arch_unit
D 90-95 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.arch_tmul
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Basic.lean`

```text
E 23-23 OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV_apply
D 25-25 OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV_eq_one
D 27-28 OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV_le_one
D 30-34 OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV_ultra
D 44-45 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero
D 47-48 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero
D 50-56 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_eq_real
D 58-61 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_le_real
D 63-74 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_le_of_pull_mul
D 76-80 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_le_of_pull
D 82-85 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_pull_le
D 87-91 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_equiv
D 93-95 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_comap
D 97-98 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_comap
D 110-115 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_le_of_push
D 117-124 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_contract_le
D 126-136 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_le_of_pull_contract
D 141-152 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_one
D 154-157 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_const
D 159-163 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.entry_le_val
D 171-187 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_pure
D 189-193 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_delta
D 195-199 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_atom
D 218-232 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_tpi
D 234-236 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_tpow
D 240-244 OAI.NumberTheory.ExtendedRiemannHypothesis.tmul_ne_zero
D 258-263 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_tmul
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/BlockRestrictions.lean`

```text
D 30-63 OAI.NumberTheory.Transcendence.Tensor.Layout.IRes.sum_shared
D 65-122 OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock.extract
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean`

```text
D 13-15 OAI.NumberTheory.ExtendedRiemannHypothesis.logBot
D 17-18 OAI.NumberTheory.ExtendedRiemannHypothesis.expBot
D 20-21 OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot
D 23-26 OAI.NumberTheory.ExtendedRiemannHypothesis.soft
D 28-31 OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock
D 33-51 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.casesOn OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.mk OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.mk.noConfusion OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.mono_kernel OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.noConfusion OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.rec OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.recOn OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.ultra OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_eq_bot OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_smul OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_tmul
D 53-60 OAI.NumberTheory.ExtendedRiemannHypothesis.Price OAI.NumberTheory.ExtendedRiemannHypothesis.Price.casesOn OAI.NumberTheory.ExtendedRiemannHypothesis.Price.direct OAI.NumberTheory.ExtendedRiemannHypothesis.Price.mk OAI.NumberTheory.ExtendedRiemannHypothesis.Price.mk.noConfusion OAI.NumberTheory.ExtendedRiemannHypothesis.Price.noConfusion OAI.NumberTheory.ExtendedRiemannHypothesis.Price.rec OAI.NumberTheory.ExtendedRiemannHypothesis.Price.recOn OAI.NumberTheory.ExtendedRiemannHypothesis.Price.toFlexPrice OAI.NumberTheory.ExtendedRiemannHypothesis.Price.width_nonneg OAI.NumberTheory.ExtendedRiemannHypothesis.Price.width_singleton
D 62-65 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real
D 67-68 OAI.NumberTheory.ExtendedRiemannHypothesis.PlanePrice
D 70-71 OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV
D 73-76 OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.casesOn OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.hom OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.mk OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.mk.noConfusion OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.noConfusion OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.rec OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.recOn OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.toPrice
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Descent.lean`

```text
D 55-57 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.logArch
D 59-63 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.finite_arch
D 65-70 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.arch_eq
D 72-75 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.arch_map
D 83-86 OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.weight_above
D 88-118 OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.ProductFormulaAt.from_subfield
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Direct.lean`

```text
D 17-25 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.Crude
D 27-31 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.Fold
D 33-35 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.Fold.crude
D 40-41 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.expBot_nsmul
D 44-54 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.le_of_log_types
D 56-56 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.word
D 59-62 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.pow_expand
D 65-75 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.word_ires
D 77-77 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.Fiber
D 80-81 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.pot
D 84-89 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.soft_expand
D 91-100 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.pot_eq
D 102-127 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.Crude.fold_of_shared
D 130-135 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.word_block
D 137-161 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.le_block_of_shared
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Admissible.lean`

```text
D 33-36 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.BelowCost
D 38-40 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Admissible
D 42-43 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Points
D 45-56 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints
D 61-65 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.upper
D 67-73 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.cold_shared
D 75-83 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.admissible_of_crude
D 85-93 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.cold_fold
D 95-120 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.split
D 122-152 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.exists_approx
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Close.lean`

```text
D 22-31 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.upgrade
D 35-41 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.samples
D 43-49 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.thermalize
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Cost.lean`

```text
D 22-23 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.logSup
D 27-29 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.entry_le_logSup
D 32-34 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.logSup_le
D 37-39 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.logSup_nonpos
D 41-48 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.logSup_eq_bot
D 50-56 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.add_logSup_le
D 58-68 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.logSup_tmul
D 70-78 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.logSup_smul
D 83-88 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.logBot_sum_le
D 90-94 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.logSup_sum_le
D 96-115 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.cost
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Extract.lean`

```text
D 13-18 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.OrbitCone
D 22-25 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.OrbitCone.coeff_le
D 27-32 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.OrbitCone.le_mul
D 34-38 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.OrbitCone.le
D 40-44 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.OrbitCone.bound
D 46-49 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.OrbitCone.le_sum
D 51-53 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.OrbitCone.nonneg
D 55-57 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.OrbitCone.refl
D 59-91 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.OrbitCone.extract
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Hull.lean`

```text
D 15-18 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.offers
D 20-22 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.hull
D 24-25 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.single_mem_offers
D 27-28 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.offers_nonempty
D 33-35 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.offers_lower
D 37-38 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.hull_glb
D 40-40 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.hull_nonneg
D 42-42 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.hull_le
D 44-46 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.hull_zero
D 48-52 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.hull_add_le
D 54-57 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.hull_sum_le
D 59-67 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.hull_map_le_mul
D 69-73 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.hull_map_le
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Minorant.lean`

```text
D 35-35 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.expW
D 37-39 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.expW_add
D 41-41 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.expW_zero
D 43-43 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.expW_bot
D 45-48 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.expW_nsmul
D 50-52 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.expW_soft
D 54-54 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.expW_nonneg
D 56-57 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.expW_strictMono
D 64-65 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.chip
D 67-69 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.mul_chip
D 71-72 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.rate
D 74-76 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.rate_nonneg
D 78-80 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.rate_zero
D 89-93 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.rate_map
D 95-99 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.rate_map_mul
D 101-104 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.rate_pull
D 106-110 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.rate_tmul
D 112-123 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.rate_smul
D 127-133 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.rate_le_rel
D 135-137 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.envelope
D 139-140 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.envelope_chip
D 142-144 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.envelope_nonneg
D 146-165 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.envelope_one
D 167-170 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.envelope_bound
D 179-180 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.q_nonneg
D 182-184 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.q_upper
D 186-203 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.q_eq_zero
D 205-214 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.q_smul
D 216-223 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.q_sum
D 225-247 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.q_mono
D 249-257 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.minorant
D 259-262 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.expW_minorant
D 266-297 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.exists_minorant
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Relay.lean`

```text
D 30-30 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.log_two
D 32-34 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Priced
D 38-46 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Priced.mul
D 48-55 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Priced.pow
D 57-78 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.relay_le
D 82-83 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.price
D 85-89 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.price_val
D 91-93 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.label_priced
D 96-97 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.bits_mul
D 99-105 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.edge_priced
D 107-108 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.slack
D 117-129 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.slack_chain
D 131-163 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.le_shared
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Score.lean`

```text
D 36-44 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.H OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.casesOn OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.height OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.mk OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.mk.noConfusion OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.noConfusion OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.pos OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.rec OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.recOn OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.s OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.t
D 55-59 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.ultra_aux
D 61-67 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.av
D 69-69 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.av_apply
D 71-71 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.ultra
D 73-77 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.av_bound
D 81-82 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.Space
D 86-89 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.gap
D 91-93 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.balance
D 95-97 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.score
D 99-102 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.continuous_balance
D 104-106 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.continuous_score
D 108-117 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.score_tmul
D 119-133 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.scores
D 135-137 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.score_mem
D 139-166 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.win
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Wire.lean`

```text
D 41-43 OAI.NumberTheory.ExtendedRiemannHypothesis.wire_ne_zero
D 49-56 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.onSites
D 58-69 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.wire_triangle
D 77-91 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.admissible_shift
D 93-96 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.WireTight
D 98-100 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.val_wire
D 108-109 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.shift
D 111-115 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.balance_shift
D 117-139 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.scoreSystem
D 143-148 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.wire_nonpos
D 150-150 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.wireBal
D 152-154 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.wireBal_nonpos
D 156-168 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.wire_triangle
D 170-189 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.wire_chain
D 191-207 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.wire_penalty
D 209-223 OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting.exists_wire_tight
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/FlexTopology.lean`

```text
D 21-22 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.pointwise
D 24-25 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace
D 27-32 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.isEmbedding_pointwise
D 37-40 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.continuous_val
D 47-54 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.continuous_real
D 58-69 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.isClosedEmbedding_pointwise
D 71-79 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.isCompact_of_bddAbove
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/Amp.lean`

```text
D 28-29 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.toll
D 33-33 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.count
D 35-40 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.sum_letters
D 46-48 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.part
D 50-52 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.low
D 54-56 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.high
D 58-67 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.tpow_split
D 73-76 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.cost_low
D 78-94 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.fin_low
D 98-116 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.arch_part
D 118-122 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.arch_low
D 124-128 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.arch_high
D 130-154 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.val_high
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/ArchOnly.lean`

```text
D 13-22 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.ArchOnly
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/Arithmetic.lean`

```text
D 28-30 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.cost
D 32-71 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.rescale
D 73-79 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.abv_sum_le
D 82-105 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.cutoff
D 107-139 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.glue
D 141-157 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.hasMean_of_support
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/Obstruction.lean`

```text
D 47-49 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.val_smul_eq
D 51-55 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.val_smul_le
D 57-59 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.val_tpow_eq
D 61-64 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.arch_tpow_le
D 68-71 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.gap_gt
D 73-90 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.stability
D 94-101 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Pair OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Pair.arch OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Pair.casesOn OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Pair.cheap OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Pair.fin OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Pair.mk OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Pair.price OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Pair.rec OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Pair.recOn
D 103-133 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Pair.amplify
D 135-183 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Pair.endgame
D 186-191 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.small
D 193-194 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.large
D 197-203 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.arch_bound
D 205-227 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Pair.obstruction
D 229-279 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.archOnly_height
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/Spec.lean`

```text
D 22-33 OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.height
D 35-39 OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.tpUpper
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/HeightProfile.lean`

```text
D 30-32 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.fee
D 34-35 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.fee_empty
D 39-42 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.fee_zero
D 44-46 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.exp_fee
D 48-52 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.fee_eq_log
D 54-86 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.flex
D 88-93 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.exp_scaleBot
D 95-118 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.direct_fee
D 120-135 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.cold
D 139-147 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.tpUpper
D 149-178 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.archOnly
D 180-186 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.exists_of_heightObstruction
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/IRes.lean`

```text
D 18-22 OAI.NumberTheory.Transcendence.Tensor.Layout.IRes
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/IResAPI.lean`

```text
D 21-24 OAI.NumberTheory.Transcendence.Tensor.Layout.ires_iff
D 58-63 OAI.NumberTheory.Transcendence.Tensor.Layout.IRes.pull
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Convex.lean`

```text
D 20-33 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.convexOn_real
D 35-56 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.translation_le
D 58-63 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.translation
D 65-69 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.val_translation
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Coupling.lean`

```text
D 35-37 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Between
D 39-42 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Pull
D 44-48 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Splits
D 52-55 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Between.swap
D 61-69 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.single
D 72-75 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Pull.start
D 78-80 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Pull.stop
D 83-99 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.couple
D 103-160 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Splits.joint
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Cut.lean`

```text
D 26-37 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.HasCut
D 39-41 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.flipWire
D 47-50 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.v_create
D 52-55 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.v_contract
D 57-96 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.cut
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Exterior.lean`

```text
D 22-24 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.sign
D 26-28 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.sign_sq
D 30-32 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.sign_erase_self
D 34-36 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.sign_insert_self
D 38-40 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.sign_insert
D 42-56 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.sign_cancel
D 61-62 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Level
D 64-65 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.card_level
D 69-71 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.create
D 73-75 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.contract
D 77-91 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.contract_create_entry
D 93-107 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.create_contract_entry
D 109-128 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.anticommutator
D 131-132 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.nonempty_Level
D 135-171 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.exists_level
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Split.lean`

```text
D 41-60 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.diagram
D 64-68 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.val_flipWire
D 70-73 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.real_flipWire
D 78-78 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.self
D 80-94 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.move_wire
D 98-122 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.HasCut.pull
D 127-128 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.placed
D 130-133 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Billable
D 139-144 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.placed_update
D 146-181 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.HasCut.expensive
D 183-194 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.pull_self
D 196-232 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.split_step
D 234-263 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.splits
D 274-297 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.real_between
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Limit.lean`

```text
D 14-19 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Model OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Model.add OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Model.casesOn OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Model.mk OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Model.mul OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Model.one OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Model.rec OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Model.recOn OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Model.zero
D 29-36 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Model.sum
D 38-45 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Model.prod
D 54-55 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Model.comp_zero
D 57-65 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Model.pure
D 67-74 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Model.transfer
D 78-81 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Tracks
D 85-87 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Tracks.all
D 122-163 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Model.flexPrice
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Movement.lean`

```text
D 11-24 OAI.NumberTheory.Transcendence.Tensor.Layout.exists_split
D 41-46 OAI.NumberTheory.Transcendence.Tensor.Layout.map_const
D 58-67 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.via_wire
D 69-71 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.real_on_comap
D 73-76 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.log_card_nonneg
D 82-95 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.move_leg_left
D 97-103 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.move_leg
D 105-119 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.move_one
D 121-143 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.move_on
D 145-150 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.move
D 162-175 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.continuous_real_map
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/ProductFormula.lean`

```text
D 49-51 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.archEu
D 53-56 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.arch
D 64-71 OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.Sample OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.Sample.av OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.Sample.av_map OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.Sample.casesOn OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.Sample.mk OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.Sample.mk.noConfusion OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.Sample.noConfusion OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.Sample.price OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.Sample.rec OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.Sample.recOn OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.Sample.upper
D 73-80 OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.ProductFormulaAt
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Restrict.lean`

```text
D 19-42 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.restrict
D 44-51 OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.restrict
D 63-65 OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.restrict_val
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Sampling.lean`

```text
D 17-24 OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.ProductFormulaAt.sample_nonempty
D 26-44 OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.ProductFormulaAt.query
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Soft.lean`

```text
D 35-35 OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_bot
D 37-37 OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_coe
D 39-39 OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_zero
D 41-42 OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_add
D 44-47 OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_sum
D 49-51 OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_strictMono
D 53-53 OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_injective
D 57-57 OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_le_expBot
D 61-61 OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_eq_expBot
D 63-63 OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg
D 68-68 OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_eq_zero
D 74-74 OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_zero
D 76-76 OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_of_ne_zero
D 78-78 OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_eq_bot
D 80-80 OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_one
D 82-82 OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_exp
D 84-84 OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_expBot
D 86-89 OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_logBot
D 91-92 OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_le_logBot
D 94-95 OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_mono
D 97-102 OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_mul
E 111-111 OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_bot
D 113-114 OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe
D 118-119 OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_eq_bot
D 121-121 OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one
D 123-123 OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_zero
D 125-126 OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add
D 128-129 OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot
D 131-134 OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_sum
D 136-137 OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_injective
D 139-142 OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_mono
D 144-145 OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_strictMono
D 147-148 OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_le_scaleBot
D 154-154 OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero
D 156-160 OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_soft
D 162-167 OAI.NumberTheory.ExtendedRiemannHypothesis.soft_eq_bot
D 169-169 OAI.NumberTheory.ExtendedRiemannHypothesis.soft_bot
D 171-171 OAI.NumberTheory.ExtendedRiemannHypothesis.soft_empty
D 173-181 OAI.NumberTheory.ExtendedRiemannHypothesis.soft_equiv
D 183-192 OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const
D 194-203 OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const
D 205-213 OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono
D 215-221 OAI.NumberTheory.ExtendedRiemannHypothesis.le_soft
D 223-228 OAI.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card
D 234-242 OAI.NumberTheory.ExtendedRiemannHypothesis.soft_sigma
D 244-248 OAI.NumberTheory.ExtendedRiemannHypothesis.soft_fiberwise
D 250-270 OAI.NumberTheory.ExtendedRiemannHypothesis.sum_soft
D 272-274 OAI.NumberTheory.ExtendedRiemannHypothesis.nsmul_soft
D 278-283 OAI.NumberTheory.ExtendedRiemannHypothesis.expIso
D 285-286 OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_expBot
D 288-293 OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_logBot
D 295-306 OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_scaleBot
D 308-312 OAI.NumberTheory.ExtendedRiemannHypothesis.instContinuousAddWithBotReal_oAI
D 314-324 OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_soft
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Sum.lean`

```text
D 27-41 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.direct_tags
D 43-57 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.val_sum_le_soft
D 59-69 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.val_label_soft
D 71-94 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.val_shared_soft
D 96-109 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.val_wire_soft
D 111-117 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.val_shared
D 119-123 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.val_wire
D 125-128 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.val_sum_le
D 146-150 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.val_add_le
D 152-161 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.val_le_of_entry_le
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/TensorHeight.lean`

```text
D 37-44 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.noCrossing
D 46-52 OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.heightObstruction
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/API.lean`

```text
D 42-49 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_le_of_ires
D 51-54 OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.integral_bot
```

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Basic.lean`

Omitted.

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Cost.lean`

Omitted.

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Defs.lean`

Omitted.

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Expansion.lean`

Omitted.

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Pure.lean`

Omitted.

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Push.lean`

Omitted.

### `vendor/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Restrictions.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/AGL/Basic.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/AGL/Tile.lean`

```text
E 39-39 OAI.NumberTheory.Transcendence._aux_OAI_NumberTheory_Transcendence_AGL_Tile___macroRules__private_OAI_NumberTheory_Transcendence_AGL_Tile_0_OAI_NumberTheory_Transcendence_termΩ_1 OAI.NumberTheory.Transcendence._aux_OAI_NumberTheory_Transcendence_AGL_Tile___unexpand_MulAction_orbitRel_Quotient_1 OAI.NumberTheory.Transcendence.termΩ
D 429-431 OAI.NumberTheory.Transcendence.Rare
D 437-438 OAI.NumberTheory.Transcendence.Rare.mono
D 443-447 OAI.NumberTheory.Transcendence.Rare.equiv
D 449-453 OAI.NumberTheory.Transcendence.Rare.fst
D 458-461 OAI.NumberTheory.Transcendence.Rare.eval
D 463-474 OAI.NumberTheory.Transcendence.Rare.exists
D 476-479 OAI.NumberTheory.Transcendence.Rare.or
D 481-485 OAI.NumberTheory.Transcendence.Rare.fin_lt
D 487-492 OAI.NumberTheory.Transcendence.Rare.fin_boundary
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/Adelic/Basic.lean`

```text
D 47-49 OAI.NumberTheory.Transcendence.Arith.Emb.light.mono
D 61-65 OAI.NumberTheory.Transcendence.Arith.Emb.light.add
D 67-68 OAI.NumberTheory.Transcendence.Arith.Emb.light.neg
D 73-75 OAI.NumberTheory.Transcendence.Arith.Emb.light.sub
D 135-138 OAI.NumberTheory.Transcendence.Arith.Emb.light.bounded
D 161-162 OAI.NumberTheory.Transcendence.Arith.Emb.localMean_abs_le
D 172-177 OAI.NumberTheory.Transcendence.Arith.Emb.light.hasSum
D 179-183 OAI.NumberTheory.Transcendence.Arith.Emb.contribution_nonneg
D 185-186 OAI.NumberTheory.Transcendence.Arith.Emb.mean_nonneg
D 188-191 OAI.NumberTheory.Transcendence.Arith.Emb.mean_mono
D 209-210 OAI.NumberTheory.Transcendence.Arith.Emb.mean_add
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/Adelic/Defs.lean`

```text
D 34-34 OAI.NumberTheory.Transcendence.Arith.primes_fact
D 37-41 OAI.NumberTheory.Transcendence.Arith.closureAt
D 54-54 OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt
D 57-57 OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
D 60-60 OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt
D 86-89 OAI.NumberTheory.Transcendence.Arith.Emb OAI.NumberTheory.Transcendence.Arith.Emb.base OAI.NumberTheory.Transcendence.Arith.Emb.casesOn OAI.NumberTheory.Transcendence.Arith.Emb.hom OAI.NumberTheory.Transcendence.Arith.Emb.mk OAI.NumberTheory.Transcendence.Arith.Emb.mk.noConfusion OAI.NumberTheory.Transcendence.Arith.Emb.noConfusion OAI.NumberTheory.Transcendence.Arith.Emb.rec OAI.NumberTheory.Transcendence.Arith.Emb.recOn
D 100-100 OAI.NumberTheory.Transcendence.Arith.Emb.abv
D 141-141 OAI.NumberTheory.Transcendence.Arith.Emb.comap
E 146-146 OAI.NumberTheory.Transcendence.Arith.Emb.base_comap
E 152-152 OAI.NumberTheory.Transcendence.Arith.Emb.abv_comap
D 158-161 OAI.NumberTheory.Transcendence.Arith.Emb.light
D 176-195 OAI.NumberTheory.Transcendence.Arith.Emb.exists_limLinear
D 197-197 OAI.NumberTheory.Transcendence.Arith.Emb.limLinear
D 199-200 OAI.NumberTheory.Transcendence.Arith.Emb.limLinear_eq
D 202-207 OAI.NumberTheory.Transcendence.Arith.Emb.limLinear_mem
D 219-226 OAI.NumberTheory.Transcendence.Arith.Emb.exists_comp_eq
D 228-237 OAI.NumberTheory.Transcendence.Arith.Emb.card_fiber_comp
D 241-255 OAI.NumberTheory.Transcendence.Arith.Emb.expect_comp
D 263-265 OAI.NumberTheory.Transcendence.Arith.Emb.Stage OAI.NumberTheory.Transcendence.Arith.Emb.Stage.casesOn OAI.NumberTheory.Transcendence.Arith.Emb.Stage.fd OAI.NumberTheory.Transcendence.Arith.Emb.Stage.field OAI.NumberTheory.Transcendence.Arith.Emb.Stage.mk OAI.NumberTheory.Transcendence.Arith.Emb.Stage.mk.noConfusion OAI.NumberTheory.Transcendence.Arith.Emb.Stage.noConfusion OAI.NumberTheory.Transcendence.Arith.Emb.Stage.rec OAI.NumberTheory.Transcendence.Arith.Emb.Stage.recOn
D 271-272 OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instNumberFieldSubtypeMemIntermediateFieldRatField
D 274-274 OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instNonemptyStage
D 276-276 OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instPreorderStage
D 278-281 OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instIsDirectedOrderStage
D 283-288 OAI.NumberTheory.Transcendence.Arith.Emb.Stage.eventually_contains
D 293-294 OAI.NumberTheory.Transcendence.Arith.Emb.Stage.lift
D 296-297 OAI.NumberTheory.Transcendence.Arith.Emb.Stage.lift_apply
D 301-304 OAI.NumberTheory.Transcendence.Arith.Emb.Stage.approx
D 306-309 OAI.NumberTheory.Transcendence.Arith.Emb.Stage.approx_mem_Icc
D 311-317 OAI.NumberTheory.Transcendence.Arith.Emb.Stage.approx_comp
D 323-331 OAI.NumberTheory.Transcendence.Arith.Emb.localMean
D 335-337 OAI.NumberTheory.Transcendence.Arith.Emb.localMean_mem_Icc
D 339-347 OAI.NumberTheory.Transcendence.Arith.Emb.localMean_comp
D 351-353 OAI.NumberTheory.Transcendence.Arith.Emb.contribution
D 355-356 OAI.NumberTheory.Transcendence.Arith.Emb.contribution_apply
D 359-362 OAI.NumberTheory.Transcendence.Arith.Emb.mean
D 364-369 OAI.NumberTheory.Transcendence.Arith.Emb.mean_eq_of_hasSum
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/AlgHeight/Basic.lean`

```text
D 31-36 OAI.NumberTheory.Transcendence.Arith.projectiveHeight_joint
D 38-42 OAI.NumberTheory.Transcendence.Arith.projectiveHeight_junk
D 46-62 OAI.NumberTheory.Transcendence.Arith.projectiveHeight_map
D 64-71 OAI.NumberTheory.Transcendence.Arith.affineHeight_map
D 73-74 OAI.NumberTheory.Transcendence.Arith.height_map
D 82-87 OAI.NumberTheory.Transcendence.Arith.projectiveHeight_eq
D 89-92 OAI.NumberTheory.Transcendence.Arith.affineHeight_eq
D 94-101 OAI.NumberTheory.Transcendence.Arith.height_eq
D 113-117 OAI.NumberTheory.Transcendence.Arith.Emb.light_logs
D 119-120 OAI.NumberTheory.Transcendence.Arith.Emb.light_logsAff
D 122-129 OAI.NumberTheory.Transcendence.Arith.Emb.mean_logs
D 131-133 OAI.NumberTheory.Transcendence.Arith.Emb.mean_logsAff
D 135-140 OAI.NumberTheory.Transcendence.Arith.Emb.projectiveHeight_le
D 142-147 OAI.NumberTheory.Transcendence.Arith.Emb.affineHeight_le
D 155-164 OAI.NumberTheory.Transcendence.Arith.Emb.nonneg
D 168-174 OAI.NumberTheory.Transcendence.Arith.projectiveHeight_nonneg
D 176-176 OAI.NumberTheory.Transcendence.Arith.affineHeight_nonneg
D 178-178 OAI.NumberTheory.Transcendence.Arith.height_nonneg
D 180-189 OAI.NumberTheory.Transcendence.Arith.Emb.affineHeight_le'
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/AlgHeight/Defs.lean`

```text
D 26-28 OAI.NumberTheory.Transcendence.Arith.jointDegree
D 31-40 OAI.NumberTheory.Transcendence.Arith.projectiveHeight
D 42-44 OAI.NumberTheory.Transcendence.Arith.affineHeight
D 46-47 OAI.NumberTheory.Transcendence.Arith.height
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/AlgHeight/Degree.lean`

```text
D 27-30 OAI.NumberTheory.Transcendence.Arith.finiteRange_map
D 32-36 OAI.NumberTheory.Transcendence.Arith.finiteRange_map_iff
D 42-45 OAI.NumberTheory.Transcendence.Arith.finiteRange_option
D 66-67 OAI.NumberTheory.Transcendence.Arith.jointField
D 69-69 OAI.NumberTheory.Transcendence.Arith.jointDegree_eq
D 71-72 OAI.NumberTheory.Transcendence.Arith.mem_jointField
D 82-83 OAI.NumberTheory.Transcendence.Arith.jointRep
D 87-89 OAI.NumberTheory.Transcendence.Arith.finiteRange_jointRep
D 109-112 OAI.NumberTheory.Transcendence.Arith.jointField_map
D 114-120 OAI.NumberTheory.Transcendence.Arith.jointDegree_map
D 122-125 OAI.NumberTheory.Transcendence.Arith.jointDegree_pos_iff
D 142-150 OAI.NumberTheory.Transcendence.Arith.jointDegree_pos_iff_of_finite
D 173-174 OAI.NumberTheory.Transcendence.Arith.jointDegree_pos
D 176-177 OAI.NumberTheory.Transcendence.Arith.numberField_jointField
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/AlgHeight/Int.lean`

```text
D 19-35 OAI.NumberTheory.Transcendence.Arith.logHeight_intCast
D 39-43 OAI.NumberTheory.Transcendence.Arith.adjoin_intCast
D 45-46 OAI.NumberTheory.Transcendence.Arith.jointDegree_intCast
D 48-60 OAI.NumberTheory.Transcendence.Arith.projectiveHeight_intCast_of_one
D 62-80 OAI.NumberTheory.Transcendence.Arith.affineHeight_intCast
D 90-92 OAI.NumberTheory.Transcendence.Arith.height_intCast
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/AlgHeight/Logs.lean`

```text
D 29-32 OAI.NumberTheory.Transcendence.Arith.Emb.abv_mul_le
D 114-127 OAI.NumberTheory.Transcendence.Arith.Emb.log_pair
D 129-130 OAI.NumberTheory.Transcendence.Arith.Emb.light_log
D 132-133 OAI.NumberTheory.Transcendence.Arith.Emb.product_formula
D 156-157 OAI.NumberTheory.Transcendence.Arith.Emb.logs
D 159-160 OAI.NumberTheory.Transcendence.Arith.Emb.logsAff
D 175-177 OAI.NumberTheory.Transcendence.Arith.Emb.abv_le_exp_logs
D 179-187 OAI.NumberTheory.Transcendence.Arith.Emb.logs_le
D 189-190 OAI.NumberTheory.Transcendence.Arith.Emb.logs_zero
D 192-194 OAI.NumberTheory.Transcendence.Arith.Emb.abv_le_exp_logsAff
D 196-197 OAI.NumberTheory.Transcendence.Arith.Emb.logsAff_nonneg
D 199-204 OAI.NumberTheory.Transcendence.Arith.Emb.logsAff_le
D 209-210 OAI.NumberTheory.Transcendence.Arith.Emb.logs_const
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/AlgHeight/Operations.lean`

```text
D 21-24 OAI.NumberTheory.Transcendence.Arith.projectiveHeight_zero
D 37-46 OAI.NumberTheory.Transcendence.Arith.projectiveHeight_mono
D 48-53 OAI.NumberTheory.Transcendence.Arith.projectiveHeight_congr
D 95-98 OAI.NumberTheory.Transcendence.Arith.affineHeight_of_one
D 100-107 OAI.NumberTheory.Transcendence.Arith.projectiveHeight_const
D 109-110 OAI.NumberTheory.Transcendence.Arith.height_one
D 147-152 OAI.NumberTheory.Transcendence.Arith.height_inv
D 154-159 OAI.NumberTheory.Transcendence.Arith.height_pow
D 173-178 OAI.NumberTheory.Transcendence.Arith.Emb.Budget OAI.NumberTheory.Transcendence.Arith.Emb.Budget.casesOn OAI.NumberTheory.Transcendence.Arith.Emb.Budget.cost OAI.NumberTheory.Transcendence.Arith.Emb.Budget.light OAI.NumberTheory.Transcendence.Arith.Emb.Budget.mk OAI.NumberTheory.Transcendence.Arith.Emb.Budget.nonneg OAI.NumberTheory.Transcendence.Arith.Emb.Budget.rec OAI.NumberTheory.Transcendence.Arith.Emb.Budget.recOn
D 187-190 OAI.NumberTheory.Transcendence.Arith.Emb.Budget.add
D 203-206 OAI.NumberTheory.Transcendence.Arith.Emb.Budget.aff
D 213-215 OAI.NumberTheory.Transcendence.Arith.Emb.budget_logsAff
D 232-235 OAI.NumberTheory.Transcendence.Arith.affineHeight_mul_le
D 261-262 OAI.NumberTheory.Transcendence.Arith.height_mul_le
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/Gauge/Basic.lean`

```text
D 25-25 OAI.NumberTheory.Transcendence.Arith.Gauge.arch_eq
D 27-27 OAI.NumberTheory.Transcendence.Arith.Gauge.arch_eq_zero
D 29-29 OAI.NumberTheory.Transcendence.Arith.Gauge.arch_zero
D 31-32 OAI.NumberTheory.Transcendence.Arith.Gauge.arch_add
D 34-35 OAI.NumberTheory.Transcendence.Arith.Gauge.arch_neg
D 37-38 OAI.NumberTheory.Transcendence.Arith.Gauge.arch_sub
D 40-41 OAI.NumberTheory.Transcendence.Arith.Gauge.arch_const_mul
D 43-45 OAI.NumberTheory.Transcendence.Arith.Gauge.arch_mono
D 47-48 OAI.NumberTheory.Transcendence.Arith.Gauge.arch_nonneg
D 58-59 OAI.NumberTheory.Transcendence.Arith.Gauge.light_zero
D 61-62 OAI.NumberTheory.Transcendence.Arith.Gauge.Light.mono
D 64-65 OAI.NumberTheory.Transcendence.Arith.Gauge.Light.add
D 67-68 OAI.NumberTheory.Transcendence.Arith.Gauge.Light.const_mul
D 70-71 OAI.NumberTheory.Transcendence.Arith.Gauge.Light.abs
D 73-74 OAI.NumberTheory.Transcendence.Arith.Gauge.Light.neg
D 76-78 OAI.NumberTheory.Transcendence.Arith.Gauge.Light.sub
D 80-86 OAI.NumberTheory.Transcendence.Arith.Gauge.light_squeeze
D 94-94 OAI.NumberTheory.Transcendence.Arith.Gauge.mean_zero
D 99-100 OAI.NumberTheory.Transcendence.Arith.Gauge.mean_neg
D 102-105 OAI.NumberTheory.Transcendence.Arith.Gauge.mean_sub
D 109-112 OAI.NumberTheory.Transcendence.Arith.Gauge.HasMean OAI.NumberTheory.Transcendence.Arith.Gauge.HasMean.casesOn OAI.NumberTheory.Transcendence.Arith.Gauge.HasMean.eq OAI.NumberTheory.Transcendence.Arith.Gauge.HasMean.light OAI.NumberTheory.Transcendence.Arith.Gauge.HasMean.mk OAI.NumberTheory.Transcendence.Arith.Gauge.HasMean.rec OAI.NumberTheory.Transcendence.Arith.Gauge.HasMean.recOn
D 114-114 OAI.NumberTheory.Transcendence.Arith.Gauge.Light.hasMean
D 120-123 OAI.NumberTheory.Transcendence.Arith.Gauge.HasMean.le
D 125-126 OAI.NumberTheory.Transcendence.Arith.Gauge.hasMean_arch
D 128-129 OAI.NumberTheory.Transcendence.Arith.Gauge.hasMean_log
D 131-131 OAI.NumberTheory.Transcendence.Arith.Gauge.hasMean_zero
D 136-138 OAI.NumberTheory.Transcendence.Arith.Gauge.HasMean.add
D 140-142 OAI.NumberTheory.Transcendence.Arith.Gauge.HasMean.sub
D 144-146 OAI.NumberTheory.Transcendence.Arith.Gauge.HasMean.const_mul
D 148-155 OAI.NumberTheory.Transcendence.Arith.Gauge.hasMean_sum
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/Gauge/Defs.lean`

```text
D 40-50 OAI.NumberTheory.Transcendence.Arith.Gauge.System OAI.NumberTheory.Transcendence.Arith.Gauge.System.IsArch OAI.NumberTheory.Transcendence.Arith.Gauge.System.abv OAI.NumberTheory.Transcendence.Arith.Gauge.System.casesOn OAI.NumberTheory.Transcendence.Arith.Gauge.System.light OAI.NumberTheory.Transcendence.Arith.Gauge.System.mean OAI.NumberTheory.Transcendence.Arith.Gauge.System.mk OAI.NumberTheory.Transcendence.Arith.Gauge.System.mk.noConfusion OAI.NumberTheory.Transcendence.Arith.Gauge.System.noConfusion OAI.NumberTheory.Transcendence.Arith.Gauge.System.nonarch OAI.NumberTheory.Transcendence.Arith.Gauge.System.rec OAI.NumberTheory.Transcendence.Arith.Gauge.System.recOn
D 57-58 OAI.NumberTheory.Transcendence.Arith.Gauge.Light
D 60-61 OAI.NumberTheory.Transcendence.Arith.Gauge.arch
D 63-82 OAI.NumberTheory.Transcendence.Arith.Gauge.Laws OAI.NumberTheory.Transcendence.Arith.Gauge.Laws.casesOn OAI.NumberTheory.Transcendence.Arith.Gauge.Laws.light_add OAI.NumberTheory.Transcendence.Arith.Gauge.Laws.light_arch OAI.NumberTheory.Transcendence.Arith.Gauge.Laws.light_log OAI.NumberTheory.Transcendence.Arith.Gauge.Laws.light_mul OAI.NumberTheory.Transcendence.Arith.Gauge.Laws.light_of_le OAI.NumberTheory.Transcendence.Arith.Gauge.Laws.mean_add OAI.NumberTheory.Transcendence.Arith.Gauge.Laws.mean_arch OAI.NumberTheory.Transcendence.Arith.Gauge.Laws.mean_mono OAI.NumberTheory.Transcendence.Arith.Gauge.Laws.mean_mul OAI.NumberTheory.Transcendence.Arith.Gauge.Laws.mk OAI.NumberTheory.Transcendence.Arith.Gauge.Laws.product_formula OAI.NumberTheory.Transcendence.Arith.Gauge.Laws.rec OAI.NumberTheory.Transcendence.Arith.Gauge.Laws.recOn
E 111-112 OAI.NumberTheory.Transcendence.Arith.Gauge.height
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/Gauge/Det.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/Arith/Gauge/Exact.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/Arith/Gauge/Minkowski.lean`

```text
D 44-45 OAI.NumberTheory.Transcendence.Arith.Gauge.finrank_pos
D 47-54 OAI.NumberTheory.Transcendence.Arith.Gauge.finrank_mul_mean
D 59-77 OAI.NumberTheory.Transcendence.Arith.Gauge.minkowskiBound_le
D 79-85 OAI.NumberTheory.Transcendence.Arith.Gauge.exp_le_volume
D 87-107 OAI.NumberTheory.Transcendence.Arith.Gauge.exists_small_scalar
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/Gauge/NF.lean`

```text
D 28-33 OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace
E 35-35 OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place
D 37-37 OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place
D 39-40 OAI.NumberTheory.Transcendence.Arith.Gauge.mean_place
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/Gauge/NFLaws.lean`

```text
D 51-52 OAI.NumberTheory.Transcendence.Arith.Gauge.light_iff_eventually
D 54-55 OAI.NumberTheory.Transcendence.Arith.Gauge.Light.hasFiniteSupport
D 57-59 OAI.NumberTheory.Transcendence.Arith.Gauge.Light.hasSum
D 61-87 OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace
D 89-90 OAI.NumberTheory.Transcendence.Arith.Gauge.Light.eventually
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/Gauge/Operations.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/Arith/Geometry/Count.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/Arith/Geometry/Lattice.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/Arith/Geometry/Mahler.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/Arith/Geometry/Minima.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/Arith/Geometry/MinimaBasic.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/Arith/Geometry/Transfer.lean`

```text
D 21-22 OAI.NumberTheory.Transcendence.Arith.gaussian
D 24-30 OAI.NumberTheory.Transcendence.Arith.mem_gaussian
D 32-33 OAI.NumberTheory.Transcendence.Arith.I_mem_gaussian
D 35-58 OAI.NumberTheory.Transcendence.Arith.TransferLaws OAI.NumberTheory.Transcendence.Arith.TransferLaws.casesOn OAI.NumberTheory.Transcendence.Arith.TransferLaws.euclidean OAI.NumberTheory.Transcendence.Arith.TransferLaws.mk OAI.NumberTheory.Transcendence.Arith.TransferLaws.real OAI.NumberTheory.Transcendence.Arith.TransferLaws.rec OAI.NumberTheory.Transcendence.Arith.TransferLaws.recOn OAI.NumberTheory.Transcendence.Arith.TransferLaws.torus
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/Geometry/Transference.lean`

```text
D 54-91 OAI.NumberTheory.Transcendence.Arith.TransferProof.exists_short
D 93-110 OAI.NumberTheory.Transcendence.Arith.TransferProof.dual_basis
D 114-115 OAI.NumberTheory.Transcendence.Arith.TransferProof.Dual
D 117-159 OAI.NumberTheory.Transcendence.Arith.TransferProof.short_dual
D 162-191 OAI.NumberTheory.Transcendence.Arith.TransferProof.primitive
D 195-195 OAI.NumberTheory.Transcendence.Arith.TransferProof.Near
D 196-197 OAI.NumberTheory.Transcendence.Arith.TransferProof.Hyp
D 199-203 OAI.NumberTheory.Transcendence.Arith.TransferProof.Claim
D 208-211 OAI.NumberTheory.Transcendence.Arith.TransferProof.short_sq
D 214-228 OAI.NumberTheory.Transcendence.Arith.TransferProof.combine
D 230-236 OAI.NumberTheory.Transcendence.Arith.TransferProof.near_small
D 239-284 OAI.NumberTheory.Transcendence.Arith.TransferProof.project
D 289-312 OAI.NumberTheory.Transcendence.Arith.TransferProof.residue
D 316-325 OAI.NumberTheory.Transcendence.Arith.TransferProof.interpolate
D 328-363 OAI.NumberTheory.Transcendence.Arith.TransferProof.restrict
D 365-408 OAI.NumberTheory.Transcendence.Arith.TransferProof.main
D 410-429 OAI.NumberTheory.Transcendence.Arith.TransferProof.euclidean
D 431-467 OAI.NumberTheory.Transcendence.Arith.TransferProof.ellipsoid
D 471-474 OAI.NumberTheory.Transcendence.Arith.TransferProof.dual_dot
D 478-494 OAI.NumberTheory.Transcendence.Arith.TransferProof.sup_norm
D 499-543 OAI.NumberTheory.Transcendence.Arith.TransferProof.complex_ellipsoid
D 545-605 OAI.NumberTheory.Transcendence.Arith.TransferProof.torus
D 609-612 OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/Place/Approx.lean`

```text
D 38-49 OAI.NumberTheory.Transcendence.Arith.Place.denseRange_finite
D 51-62 OAI.NumberTheory.Transcendence.Arith.Place.denseRange_algebraMap_pi
D 68-77 OAI.NumberTheory.Transcendence.Arith.Place.weak_approx
D 83-86 OAI.NumberTheory.Transcendence.Arith.FinPlace.exists_small_step
D 88-96 OAI.NumberTheory.Transcendence.Arith.FinPlace.crt
D 98-111 OAI.NumberTheory.Transcendence.Arith.FinPlace.integral_cutoff
D 218-218 OAI.NumberTheory.Transcendence.Arith.FracIdeal
D 226-237 OAI.NumberTheory.Transcendence.Arith.FinPlace.radius
D 239-240 OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_eq
D 242-244 OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_pos
D 246-249 OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_nonneg
D 251-260 OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_mono
D 262-269 OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span_algebraMap
D 271-278 OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span
D 285-287 OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_le_radius
D 289-303 OAI.NumberTheory.Transcendence.Arith.FinPlace.le_iff_radius_le
D 305-307 OAI.NumberTheory.Transcendence.Arith.FinPlace.mem_iff_le_radius
D 345-360 OAI.NumberTheory.Transcendence.Arith.FinPlace.absNorm_eq_finprod
D 362-366 OAI.NumberTheory.Transcendence.Arith.FinPlace.log_absNorm
D 368-369 OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog
D 371-371 OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero
D 373-376 OAI.NumberTheory.Transcendence.Arith.FinPlace.le_floorLog_iff
D 378-379 OAI.NumberTheory.Transcendence.Arith.FinPlace.step_floorLog_le
D 386-390 OAI.NumberTheory.Transcendence.Arith.FinPlace.le_step_floorLog_iff
D 392-395 OAI.NumberTheory.Transcendence.Arith.FinPlace.step_floorLog_eq
D 397-399 OAI.NumberTheory.Transcendence.Arith.FinPlace.idealOfBox
D 401-402 OAI.NumberTheory.Transcendence.Arith.FinPlace.idealOfBox_ne_zero
D 406-410 OAI.NumberTheory.Transcendence.Arith.FinPlace.count_idealOfBox
D 412-414 OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_idealOfBox
D 416-418 OAI.NumberTheory.Transcendence.Arith.FinPlace.mem_idealOfBox
D 420-429 OAI.NumberTheory.Transcendence.Arith.FinPlace.exists_fracIdeal
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/Place/Budget.lean`

```text
D 29-30 OAI.NumberTheory.Transcendence.Arith.Place.abvMax
D 35-36 OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero
D 40-42 OAI.NumberTheory.Transcendence.Arith.Place.le_abvMax
D 44-45 OAI.NumberTheory.Transcendence.Arith.Place.abvMax_le
D 47-49 OAI.NumberTheory.Transcendence.Arith.Place.abvMax_pos
D 51-54 OAI.NumberTheory.Transcendence.Arith.Place.exists_eq_abvMax
D 56-60 OAI.NumberTheory.Transcendence.Arith.Place.eventually_abvMax_le_one
D 62-66 OAI.NumberTheory.Transcendence.Arith.Place.eventually_abvMax
D 68-70 OAI.NumberTheory.Transcendence.Arith.Place.hasFiniteMulSupport_abvMax
D 72-78 OAI.NumberTheory.Transcendence.Arith.Place.hasFiniteSupport_log_abvMax
D 80-89 OAI.NumberTheory.Transcendence.Arith.Place.abvMax_fin_pow
D 91-95 OAI.NumberTheory.Transcendence.Arith.Place.hasFiniteMulSupport_abvMax_pow
D 97-104 OAI.NumberTheory.Transcendence.Arith.Place.mulHeight_eq
D 106-112 OAI.NumberTheory.Transcendence.Arith.Place.logHeight_eq_finsum
D 114-120 OAI.NumberTheory.Transcendence.Arith.Place.logHeight_eq
D 200-208 OAI.NumberTheory.Transcendence.Arith.Place.log_abvMax_le_logHeight
D 210-214 OAI.NumberTheory.Transcendence.Arith.Place.abvMax_le_exp_logHeight
D 243-248 OAI.NumberTheory.Transcendence.Arith.Place.finite_range_elim
D 250-252 OAI.NumberTheory.Transcendence.Arith.Place.one_le_abvMax_elim
D 254-257 OAI.NumberTheory.Transcendence.Arith.Place.abv_le_exp_logHeight
D 277-280 OAI.NumberTheory.Transcendence.Arith.Emb.light_log_abvMax
D 282-288 OAI.NumberTheory.Transcendence.Arith.Emb.mean_log_abvMax
D 292-298 OAI.NumberTheory.Transcendence.Arith.Place.normalized_logHeight_comp
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean`

```text
D 40-42 OAI.NumberTheory.Transcendence.Arith.FinPlace
D 44-47 OAI.NumberTheory.Transcendence.Arith.Place OAI.NumberTheory.Transcendence.Arith.Place.casesOn OAI.NumberTheory.Transcendence.Arith.Place.ctorElim OAI.NumberTheory.Transcendence.Arith.Place.fin OAI.NumberTheory.Transcendence.Arith.Place.fin.elim OAI.NumberTheory.Transcendence.Arith.Place.fin.noConfusion OAI.NumberTheory.Transcendence.Arith.Place.inf OAI.NumberTheory.Transcendence.Arith.Place.inf.elim OAI.NumberTheory.Transcendence.Arith.Place.inf.noConfusion OAI.NumberTheory.Transcendence.Arith.Place.noConfusion OAI.NumberTheory.Transcendence.Arith.Place.rec OAI.NumberTheory.Transcendence.Arith.Place.recOn
D 56-58 OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime
D 60-60 OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_mem
D 62-63 OAI.NumberTheory.Transcendence.Arith.FinPlace.intCast_mem
D 65-66 OAI.NumberTheory.Transcendence.Arith.FinPlace.natCast_mem
D 68-70 OAI.NumberTheory.Transcendence.Arith.FinPlace.prime_mem_iff
D 72-73 OAI.NumberTheory.Transcendence.Arith.FinPlace.under_int
D 75-75 OAI.NumberTheory.Transcendence.Arith.FinPlace.place
D 77-78 OAI.NumberTheory.Transcendence.Arith.FinPlace.e
D 80-81 OAI.NumberTheory.Transcendence.Arith.FinPlace.f
D 83-83 OAI.NumberTheory.Transcendence.Arith.FinPlace.deg
D 85-87 OAI.NumberTheory.Transcendence.Arith.FinPlace.e_pos
D 89-91 OAI.NumberTheory.Transcendence.Arith.FinPlace.f_pos
D 93-93 OAI.NumberTheory.Transcendence.Arith.FinPlace.deg_pos
D 95-96 OAI.NumberTheory.Transcendence.Arith.FinPlace.mathlib
D 98-99 OAI.NumberTheory.Transcendence.Arith.FinPlace.absNorm_eq
D 101-106 OAI.NumberTheory.Transcendence.Arith.FinPlace.isNonarchimedean'
D 108-121 OAI.NumberTheory.Transcendence.Arith.FinPlace.abv
D 123-123 OAI.NumberTheory.Transcendence.Arith.FinPlace.isNonarchimedean
D 125-126 OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_pow_deg
D 128-131 OAI.NumberTheory.Transcendence.Arith.FinPlace.comap
D 138-139 OAI.NumberTheory.Transcendence.Arith.FinPlace.mem_comap_asIdeal
D 141-147 OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_comap
D 151-153 OAI.NumberTheory.Transcendence.Arith.PPlace
D 159-159 OAI.NumberTheory.Transcendence.Arith.PPlace.place
D 170-173 OAI.NumberTheory.Transcendence.Arith.Place.abv
D 175-177 OAI.NumberTheory.Transcendence.Arith.Place.deg
D 179-182 OAI.NumberTheory.Transcendence.Arith.Place.base
D 184-184 OAI.NumberTheory.Transcendence.Arith.Place.IsInf
D 186-186 OAI.NumberTheory.Transcendence.Arith.Place.weight
D 191-191 OAI.NumberTheory.Transcendence.Arith.Place.abv_inf
D 192-192 OAI.NumberTheory.Transcendence.Arith.Place.abv_fin
E 194-194 OAI.NumberTheory.Transcendence.Arith.Place.deg_inf
E 196-196 OAI.NumberTheory.Transcendence.Arith.Place.deg_fin
E 197-197 OAI.NumberTheory.Transcendence.Arith.Place.base_inf
E 198-198 OAI.NumberTheory.Transcendence.Arith.Place.base_fin
D 199-199 OAI.NumberTheory.Transcendence.Arith.Place.isInf_inf
D 200-200 OAI.NumberTheory.Transcendence.Arith.Place.not_isInf_fin
D 206-209 OAI.NumberTheory.Transcendence.Arith.Place.deg_pos
D 211-215 OAI.NumberTheory.Transcendence.Arith.Place.weight_pos
D 217-220 OAI.NumberTheory.Transcendence.Arith.Place.isNonarchimedean
D 222-225 OAI.NumberTheory.Transcendence.Arith.Place.comap
D 234-236 OAI.NumberTheory.Transcendence.Arith.Place.base_comap
D 244-248 OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_lt_one_iff
D 254-267 OAI.NumberTheory.Transcendence.Arith.Place.exists_one_lt_abv
D 269-271 OAI.NumberTheory.Transcendence.Arith.Place.Completion OAI.NumberTheory.Transcendence.Arith.Place.Completion.casesOn OAI.NumberTheory.Transcendence.Arith.Place.Completion.mk OAI.NumberTheory.Transcendence.Arith.Place.Completion.mk.noConfusion OAI.NumberTheory.Transcendence.Arith.Place.Completion.noConfusion OAI.NumberTheory.Transcendence.Arith.Place.Completion.rec OAI.NumberTheory.Transcendence.Arith.Place.Completion.recOn OAI.NumberTheory.Transcendence.Arith.Place.Completion.toRaw
D 273-277 OAI.NumberTheory.Transcendence.Arith.Place.completionEquivRaw
D 279-293 OAI.NumberTheory.Transcendence.Arith.Place.instNormedFieldCompletion
D 295-298 OAI.NumberTheory.Transcendence.Arith.Place.completionEquiv
D 300-302 OAI.NumberTheory.Transcendence.Arith.Place.instAlgebraCompletion
D 304-305 OAI.NumberTheory.Transcendence.Arith.Place.instCharZeroCompletion
D 314-316 OAI.NumberTheory.Transcendence.Arith.Place.norm_algebraMap
D 318-325 OAI.NumberTheory.Transcendence.Arith.Place.denseRange_algebraMap
D 353-355 OAI.NumberTheory.Transcendence.Arith.Place.isometry_comp_withAbs
E 381-381 OAI.NumberTheory.Transcendence.Arith.PPlace.abv_place
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/Place/Infinity.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/Arith/Place/Padic.lean`

```text
D 35-43 OAI.NumberTheory.Transcendence.Arith.PPlace.exists_place
D 45-47 OAI.NumberTheory.Transcendence.Arith.PPlace.ofHom
D 49-52 OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom
D 56-60 OAI.NumberTheory.Transcendence.Arith.PPlace.ofHom_eq_iff
D 66-66 OAI.NumberTheory.Transcendence.Arith.PPlace.ofEmb
D 68-68 OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty
D 246-259 OAI.NumberTheory.Transcendence.Arith.FinPlace.exists_common_principal_pow
D 263-270 OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_of_span_eq_pow
D 272-277 OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_of_span_eq_pow_ne
D 285-325 OAI.NumberTheory.Transcendence.Arith.PPlace.card_fiber
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/Place/Product.lean`

```text
D 30-30 OAI.NumberTheory.Transcendence.Arith.Place.inf_injective
D 32-32 OAI.NumberTheory.Transcendence.Arith.Place.fin_injective
D 34-49 OAI.NumberTheory.Transcendence.Arith.Place.finprod_split OAI.NumberTheory.Transcendence.Arith.Place.finsum_split
D 51-61 OAI.NumberTheory.Transcendence.Arith.Place.finprod_abv_pow_deg
D 63-76 OAI.NumberTheory.Transcendence.Arith.Place.product_formula
D 86-94 OAI.NumberTheory.Transcendence.Arith.finsum_fiber
D 96-106 OAI.NumberTheory.Transcendence.Arith.hasFiniteSupport_fiber
D 108-113 OAI.NumberTheory.Transcendence.Arith.hasSum_finsum
D 115-118 OAI.NumberTheory.Transcendence.Arith.hasSum_fiber
D 126-129 OAI.NumberTheory.Transcendence.Arith.Emb.place
D 136-139 OAI.NumberTheory.Transcendence.Arith.Emb.base_place
D 141-144 OAI.NumberTheory.Transcendence.Arith.Emb.place_abv
D 146-148 OAI.NumberTheory.Transcendence.Arith.Emb.place_comap
D 150-163 OAI.NumberTheory.Transcendence.Arith.Emb.card_place_fiber
D 172-192 OAI.NumberTheory.Transcendence.Arith.Emb.expect_place
D 196-205 OAI.NumberTheory.Transcendence.Arith.Emb.light_comp_place
D 213-216 OAI.NumberTheory.Transcendence.Arith.Emb.contribution_comp_place
D 218-223 OAI.NumberTheory.Transcendence.Arith.Emb.mean_comp_place
D 225-227 OAI.NumberTheory.Transcendence.Arith.Emb.mean_place
D 233-235 OAI.NumberTheory.Transcendence.Arith.Place.hasFiniteSupport_comap
D 237-241 OAI.NumberTheory.Transcendence.Arith.Place.weighted_comap
D 243-250 OAI.NumberTheory.Transcendence.Arith.Place.sum_weight_comap
D 252-255 OAI.NumberTheory.Transcendence.Arith.Place.comap_surjective
D 257-259 OAI.NumberTheory.Transcendence.Arith.Place.sum_weight_base
D 283-291 OAI.NumberTheory.Transcendence.Arith.Place.weight_le_one
D 293-295 OAI.NumberTheory.Transcendence.Arith.Place.inv_finrank_le_weight
D 297-299 OAI.NumberTheory.Transcendence.Arith.Place.deg_le_finrank
D 301-302 OAI.NumberTheory.Transcendence.Arith.Place.rat_deg
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/Place/Relative.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/Arith/Place/RelativeLemmas.lean`

```text
D 25-26 OAI.NumberTheory.Transcendence.Arith.Place.Above
D 28-29 OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove
D 30-32 OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove
D 60-64 OAI.NumberTheory.Transcendence.Arith.Place.sum_weight_above
D 300-300 OAI.NumberTheory.Transcendence.Arith.FinPlace.over
D 489-489 OAI.NumberTheory.Transcendence.Arith.FinPlace.Above
D 495-500 OAI.NumberTheory.Transcendence.Arith.FinPlace.aboveEquiv
D 502-502 OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove
D 503-503 OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove
```

### `vendor/OAI/NumberTheory/Transcendence/Arith/Place/Value.lean`

```text
D 33-34 OAI.NumberTheory.Transcendence.Arith.FinPlace.step
D 36-38 OAI.NumberTheory.Transcendence.Arith.FinPlace.one_lt_step
D 40-40 OAI.NumberTheory.Transcendence.Arith.FinPlace.step_pos
D 42-43 OAI.NumberTheory.Transcendence.Arith.FinPlace.step_pow_e
D 45-46 OAI.NumberTheory.Transcendence.Arith.FinPlace.step_pow_deg
D 48-48 OAI.NumberTheory.Transcendence.Arith.FinPlace.one_lt_step_nn
D 50-52 OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal
D 54-54 OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_nonneg
D 56-57 OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_strictMono
D 59-62 OAI.NumberTheory.Transcendence.Arith.FinPlace.toNNReal_exp
E 64-64 OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_zero
D 68-69 OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_exp
D 71-79 OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_eq_val
D 81-83 OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_eq_step
D 85-87 OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_eq_step_zpow_iff
D 89-91 OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_le_step_zpow_iff
D 97-98 OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_le_iff
D 100-101 OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_le_one_iff
D 103-104 OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_le_one
D 106-107 OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_eq_one_iff
D 109-112 OAI.NumberTheory.Transcendence.Arith.FinPlace.mem_pow_iff
D 114-120 OAI.NumberTheory.Transcendence.Arith.FinPlace.isIntegral_iff
D 122-132 OAI.NumberTheory.Transcendence.Arith.FinPlace.valuation_resPrime
D 134-136 OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_resPrime
D 138-140 OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_resPrime_lt_one
D 142-143 OAI.NumberTheory.Transcendence.Arith.FinPlace.isNontrivial
D 147-159 OAI.NumberTheory.Transcendence.Arith.abv_le_one_of_isIntegral
D 165-182 OAI.NumberTheory.Transcendence.Arith.FinPlace.isEquiv_iff
D 184-187 OAI.NumberTheory.Transcendence.Arith.FinPlace.eq_of_equiv
D 189-190 OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_injective
D 192-229 OAI.NumberTheory.Transcendence.Arith.FinPlace.exists_equiv
D 231-241 OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_eq_of_equiv
D 243-261 OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap
D 274-282 OAI.NumberTheory.Transcendence.Arith.PPlace.exists_abv_eq
D 284-286 OAI.NumberTheory.Transcendence.Arith.PPlace.abv_injective
D 290-296 OAI.NumberTheory.Transcendence.Arith.FinPlace.rat_resPrime_injective
D 306-310 OAI.NumberTheory.Transcendence.Arith.Place.abv_comap
D 312-314 OAI.NumberTheory.Transcendence.Arith.Place.isNontrivial
D 316-321 OAI.NumberTheory.Transcendence.Arith.Place.not_isEquiv_fin_inf
D 323-329 OAI.NumberTheory.Transcendence.Arith.Place.isEquiv_iff_eq
D 331-332 OAI.NumberTheory.Transcendence.Arith.Place.abv_injective
D 334-335 OAI.NumberTheory.Transcendence.Arith.Place.ext
D 350-355 OAI.NumberTheory.Transcendence.Arith.Place.finite_isInf
D 362-370 OAI.NumberTheory.Transcendence.Arith.Place.eventually_iff_fin
D 372-381 OAI.NumberTheory.Transcendence.Arith.Place.eventually_one
D 383-385 OAI.NumberTheory.Transcendence.Arith.Place.hasFiniteMulSupport
D 387-391 OAI.NumberTheory.Transcendence.Arith.Place.eventually_le_one
D 393-398 OAI.NumberTheory.Transcendence.Arith.Place.eventually_log
D 400-402 OAI.NumberTheory.Transcendence.Arith.Place.hasFiniteSupport_log
D 417-427 OAI.NumberTheory.Transcendence.Arith.FinPlace.finite_resPrime
D 432-440 OAI.NumberTheory.Transcendence.Arith.Place.finite_base
D 445-449 OAI.NumberTheory.Transcendence.Arith.Place.finite_comap
```

### `vendor/OAI/NumberTheory/Transcendence/Basic.lean`

```text
D 10-12 OAI.NumberTheory.Transcendence.qbar
```

### `vendor/OAI/NumberTheory/Transcendence/Drive/AGL.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/Exponential/Displacement/EquivariantDerivation.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/Exponential/Displacement/Interpolation.lean`

```text
D 117-136 OAI.NumberTheory.Transcendence.Exponential.Displacement.clear_of_closure
D 141-156 OAI.NumberTheory.Transcendence.Exponential.Displacement.clear_of_adjoin_aux
D 166-171 OAI.NumberTheory.Transcendence.Exponential.Displacement.clear_of_rat_adjoin
```

### `vendor/OAI/NumberTheory/Transcendence/Exponential/Displacement/Witness.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/Fields/Automorphism.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/Fields/Core.lean`

```text
D 27-29 IntermediateField.adjoinSet
D 129-131 IntermediateField.acl
D 133-134 IntermediateField.mem_acl
D 267-268 IntermediateField.matroid_indep
D 270-273 IntermediateField.matroid_closure
D 463-468 IntermediateField.exists_basis_subset
```

### `vendor/OAI/NumberTheory/Transcendence/Fields/Kaehler.lean`

```text
D 31-37 OAI.NumberTheory.Transcendence.Fields.exists_linearMap
D 39-45 OAI.NumberTheory.Transcendence.Fields.li_iff_dual
D 89-95 OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential
D 260-263 OAI.NumberTheory.Transcendence.Fields.exists_derivation
```

### `vendor/OAI/NumberTheory/Transcendence/Groups/MatrixField.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/Hermite.lean`

```text
D 23-36 OAI.NumberTheory.Transcendence.Hermite.sum_multiplicity_le
```

### `vendor/OAI/NumberTheory/Transcendence/MatrixApprox/Basic.lean`

```text
D 27-31 OAI.NumberTheory.Transcendence.MatrixApprox.rank_add_le
D 35-35 OAI.NumberTheory.Transcendence.MatrixApprox.LowRank.mono
D 39-39 OAI.NumberTheory.Transcendence.MatrixApprox.LowRank.zero
D 41-49 OAI.NumberTheory.Transcendence.MatrixApprox.LowRank.eq_zero
D 51-52 OAI.NumberTheory.Transcendence.MatrixApprox.LowRank.width
D 54-55 OAI.NumberTheory.Transcendence.MatrixApprox.LowRank.height
D 57-60 OAI.NumberTheory.Transcendence.MatrixApprox.LowRank.add
D 62-63 OAI.NumberTheory.Transcendence.MatrixApprox.LowRank.mul_right
D 65-66 OAI.NumberTheory.Transcendence.MatrixApprox.LowRank.mul_left
D 68-70 OAI.NumberTheory.Transcendence.MatrixApprox.LowRank.mul
D 85-87 OAI.NumberTheory.Transcendence.MatrixApprox.LowRank.submatrix
D 92-101 OAI.NumberTheory.Transcendence.MatrixApprox.LowRank.finset_sum
D 117-135 OAI.NumberTheory.Transcendence.MatrixApprox.LowRank.of_cols
```

### `vendor/OAI/NumberTheory/Transcendence/MatrixApprox/Chain.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/MatrixApprox/Coords.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/MatrixApprox/Defs.lean`

```text
D 33-35 OAI.NumberTheory.Transcendence.MatrixApprox.LowRank
D 85-87 OAI.NumberTheory.Transcendence.MatrixApprox.piKronecker
D 89-91 OAI.NumberTheory.Transcendence.MatrixApprox.piKronecker_apply
```

### `vendor/OAI/NumberTheory/Transcendence/MatrixApprox/Factor.lean`

```text
D 36-37 OAI.NumberTheory.Transcendence.MatrixApprox.basisMap
D 39-42 OAI.NumberTheory.Transcendence.MatrixApprox.basisMap_apply
D 70-74 OAI.NumberTheory.Transcendence.MatrixApprox.mul_basisMap
D 76-80 OAI.NumberTheory.Transcendence.MatrixApprox.basisMap_transpose_mul
D 82-84 OAI.NumberTheory.Transcendence.MatrixApprox.submatrix_eq
D 97-102 OAI.NumberTheory.Transcendence.MatrixApprox.basisMap_left_inv
D 132-136 OAI.NumberTheory.Transcendence.MatrixApprox.extend_mul_extend
D 183-194 OAI.NumberTheory.Transcendence.MatrixApprox.range_le_iff_exists_mul
D 200-204 OAI.NumberTheory.Transcendence.MatrixApprox.exists_factor_cols
D 210-219 OAI.NumberTheory.Transcendence.MatrixApprox.skeleton
D 223-233 OAI.NumberTheory.Transcendence.MatrixApprox.le_rank_iff_op
D 239-241 OAI.NumberTheory.Transcendence.MatrixApprox.op_to_rank
D 243-246 OAI.NumberTheory.Transcendence.MatrixApprox.factor_rank
D 248-257 OAI.NumberTheory.Transcendence.MatrixApprox.rank_le_iff_factor
D 416-428 OAI.NumberTheory.Transcendence.MatrixApprox.rank_blockDiagonal'
D 430-435 OAI.NumberTheory.Transcendence.MatrixApprox.rank_blockDiagonal
D 442-445 OAI.NumberTheory.Transcendence.MatrixApprox.LowRank.blockDiagonal
```

### `vendor/OAI/NumberTheory/Transcendence/MatrixApprox/PiKronecker.lean`

```text
D 21-23 OAI.NumberTheory.Transcendence.MatrixApprox.piKVec
E 28-29 OAI.NumberTheory.Transcendence.MatrixApprox.piKVec_apply
D 167-172 OAI.NumberTheory.Transcendence.MatrixApprox.piKronecker_split
D 180-186 OAI.NumberTheory.Transcendence.MatrixApprox.piKronecker_update
D 197-200 OAI.NumberTheory.Transcendence.MatrixApprox.piKronecker_eq_zero
D 217-221 OAI.NumberTheory.Transcendence.MatrixApprox.piKronecker_one
D 240-251 OAI.NumberTheory.Transcendence.MatrixApprox.piKroneckerMulti
E 253-254 OAI.NumberTheory.Transcendence.MatrixApprox.piKroneckerMulti_apply
D 258-260 OAI.NumberTheory.Transcendence.MatrixApprox.piKVec_dotProduct
D 274-278 OAI.NumberTheory.Transcendence.MatrixApprox.piKronecker_mul
D 282-287 OAI.NumberTheory.Transcendence.MatrixApprox.piKroneckerHom
D 296-298 OAI.NumberTheory.Transcendence.MatrixApprox.isUnit_piKronecker
```

### `vendor/OAI/NumberTheory/Transcendence/MatrixApprox/Tensor.lean`

```text
D 155-167 OAI.NumberTheory.Transcendence.MatrixApprox.rank_piKronecker
D 169-172 OAI.NumberTheory.Transcendence.MatrixApprox.LowRank.piKronecker
```

### `vendor/OAI/NumberTheory/Transcendence/MumfordTate/L/Tape.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/PeriodRelations/Score/Basic.lean`

```text
D 43-45 OAI.NumberTheory.Transcendence.PeriodRelations.Score.IsScore
D 47-48 OAI.NumberTheory.Transcendence.PeriodRelations.Score.total
D 55-56 OAI.NumberTheory.Transcendence.PeriodRelations.Score.IsScore.const
D 58-58 OAI.NumberTheory.Transcendence.PeriodRelations.Score.IsScore.zero
D 69-71 OAI.NumberTheory.Transcendence.PeriodRelations.Score.IsScore.add
D 73-76 OAI.NumberTheory.Transcendence.PeriodRelations.Score.IsScore.mul
D 114-119 OAI.NumberTheory.Transcendence.PeriodRelations.Score.IsScore.factor
D 125-129 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Hit
D 131-134 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Bid
D 136-138 OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate
D 140-143 OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee
D 148-150 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Hit.nonneg
D 152-163 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Hit.bound
D 165-172 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Bid.bound
D 174-185 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Hit.pi
D 187-189 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Hit.pow
D 191-192 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Hit.bid
D 194-196 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Bid.le
D 198-198 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Hit.le
D 200-201 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Bid.zero
D 203-204 OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_le
D 208-208 OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_nonneg
D 210-212 OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_le_of_bound
D 214-216 OAI.NumberTheory.Transcendence.PeriodRelations.Score.mask_le_rate
D 218-219 OAI.NumberTheory.Transcendence.PeriodRelations.Score.le_rate
D 221-228 OAI.NumberTheory.Transcendence.PeriodRelations.Score.entry_le_rate
D 230-231 OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_const
D 233-234 OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_plain
D 236-238 OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
D 241-243 OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_pos
D 248-249 OAI.NumberTheory.Transcendence.PeriodRelations.Score.exp_fee
D 253-261 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Hit.equiv
D 263-268 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Hit.equiv_iff
D 282-290 OAI.NumberTheory.Transcendence.PeriodRelations.Score.hit_pow_mul
D 292-297 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Hit.repeat
D 301-305 OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_limit
D 311-316 OAI.NumberTheory.Transcendence.PeriodRelations.Score.hit_transpose
D 318-324 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Bid.pi
D 327-332 OAI.NumberTheory.Transcendence.PeriodRelations.Score.le_rate_pi
D 336-350 OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_pow
D 355-370 OAI.NumberTheory.Transcendence.PeriodRelations.Score.sum_words
D 372-387 OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_le_ticket
```

### `vendor/OAI/NumberTheory/Transcendence/PeriodRelations/Score/Sectors.lean`

```text
D 30-33 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Keys OAI.NumberTheory.Transcendence.PeriodRelations.Score.Keys.casesOn OAI.NumberTheory.Transcendence.PeriodRelations.Score.Keys.idx OAI.NumberTheory.Transcendence.PeriodRelations.Score.Keys.mk OAI.NumberTheory.Transcendence.PeriodRelations.Score.Keys.mk.noConfusion OAI.NumberTheory.Transcendence.PeriodRelations.Score.Keys.noConfusion OAI.NumberTheory.Transcendence.PeriodRelations.Score.Keys.rec OAI.NumberTheory.Transcendence.PeriodRelations.Score.Keys.recOn OAI.NumberTheory.Transcendence.PeriodRelations.Score.Keys.site
D 35-39 OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite
D 41-42 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Sector
D 46-48 OAI.NumberTheory.Transcendence.PeriodRelations.Score.sect
D 52-58 OAI.NumberTheory.Transcendence.PeriodRelations.Score.sect_at
D 60-62 OAI.NumberTheory.Transcendence.PeriodRelations.Score.sect_local
D 66-78 OAI.NumberTheory.Transcendence.PeriodRelations.Score.IsScore.total_eq
D 80-81 OAI.NumberTheory.Transcendence.PeriodRelations.Score.mask
D 83-85 OAI.NumberTheory.Transcendence.PeriodRelations.Score.mask_pure
D 87-88 OAI.NumberTheory.Transcendence.PeriodRelations.Score.sample
D 90-94 OAI.NumberTheory.Transcendence.PeriodRelations.Score.total_mask
D 99-102 OAI.NumberTheory.Transcendence.PeriodRelations.Score.sum_mask
D 104-105 OAI.NumberTheory.Transcendence.PeriodRelations.Score.piece
D 107-108 OAI.NumberTheory.Transcendence.PeriodRelations.Score.sum_piece
D 110-113 OAI.NumberTheory.Transcendence.PeriodRelations.Score.total_piece
D 128-135 OAI.NumberTheory.Transcendence.PeriodRelations.Score.piece_le_map
D 137-155 OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_le_of_tickets
D 157-164 OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_le_of_sector
D 166-173 OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_le_iff_sector_map
D 188-200 OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_le_iff_sector_map
D 209-217 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic
D 219-220 OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_plain
D 222-223 OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero
D 226-228 OAI.NumberTheory.Transcendence.PeriodRelations.Score.logρ_eq
D 230-248 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic.fee_joint
D 250-256 OAI.NumberTheory.Transcendence.PeriodRelations.Score.logρ_const
D 258-262 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic.fee_smul_le
D 264-271 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic.fee_smul
D 283-290 OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic.log_smul
```

### `vendor/OAI/NumberTheory/Transcendence/PolyAction/Coords.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/PolyAction/Defs.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/PolyAction/Span.lean`

```text
D 31-47 OAI.NumberTheory.Transcendence.PolyAction.span_evalVec_of_test
D 96-111 OAI.NumberTheory.Transcendence.PolyAction.exists_basis_evalVec
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/CAT/Basic.lean`

```text
D 25-29 OAI.NumberTheory.Transcendence.Schanuel.CAT.Space OAI.NumberTheory.Transcendence.Schanuel.CAT.Space.casesOn OAI.NumberTheory.Transcendence.Schanuel.CAT.Space.mk OAI.NumberTheory.Transcendence.Schanuel.CAT.Space.rec OAI.NumberTheory.Transcendence.Schanuel.CAT.Space.recOn OAI.NumberTheory.Transcendence.Schanuel.CAT.Space.segment
D 33-35 OAI.NumberTheory.Transcendence.Schanuel.CAT.chord
D 37-41 OAI.NumberTheory.Transcendence.Schanuel.CAT.cn
D 45-54 OAI.NumberTheory.Transcendence.Schanuel.CAT.eq_chord
D 64-66 OAI.NumberTheory.Transcendence.Schanuel.CAT.chord_same
D 68-85 OAI.NumberTheory.Transcendence.Schanuel.CAT.chord_endpoints
D 87-88 OAI.NumberTheory.Transcendence.Schanuel.CAT.dist_chord_left
D 90-91 OAI.NumberTheory.Transcendence.Schanuel.CAT.dist_chord_right
D 93-97 OAI.NumberTheory.Transcendence.Schanuel.CAT.chord_symm
D 114-122 OAI.NumberTheory.Transcendence.Schanuel.CAT.dist_chord_tip
D 124-127 OAI.NumberTheory.Transcendence.Schanuel.CAT.dist_chord_le
D 176-176 OAI.NumberTheory.Transcendence.Schanuel.CAT.halfTime
D 178-178 OAI.NumberTheory.Transcendence.Schanuel.CAT.coe_halfTime
D 179-179 OAI.NumberTheory.Transcendence.Schanuel.CAT.symm_halfTime
D 181-182 OAI.NumberTheory.Transcendence.Schanuel.CAT.chord_halfTime_symm
D 184-186 OAI.NumberTheory.Transcendence.Schanuel.CAT.Geoconvex
D 226-233 OAI.NumberTheory.Transcendence.Schanuel.CAT.Geoconvex.closedBall
D 257-259 OAI.NumberTheory.Transcendence.Schanuel.CAT.cross
D 268-269 OAI.NumberTheory.Transcendence.Schanuel.CAT.cross_neg
D 281-294 OAI.NumberTheory.Transcendence.Schanuel.CAT.cn_joint
D 296-304 OAI.NumberTheory.Transcendence.Schanuel.CAT.polar
D 306-314 OAI.NumberTheory.Transcendence.Schanuel.CAT.cross_le
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/Cube/Amplification.lean`

```text
D 16-24 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Ready OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Ready.casesOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Ready.core OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Ready.mk OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Ready.motion OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Ready.nn OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Ready.pay OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Ready.rec OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Ready.recOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Ready.small
D 26-46 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.prep
D 50-98 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Ready.frame
D 103-106 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.tiles_real
D 109-113 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.core_real
D 116-131 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.hull
D 133-166 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Ready.tile_bound
D 168-179 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Ready.lower
D 181-213 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Ready.good
D 215-219 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.wins
D 223-228 OAI.NumberTheory.Transcendence.Schanuel.Cube.of_estimates
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/Cube/Basic.lean`

```text
D 18-33 OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline.B OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline.C OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline.U OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline.b OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline.casesOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline.fintype OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline.mk OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline.mk.noConfusion OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline.nhds OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline.noConfusion OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline.nonempty OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline.nonneg OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline.rec OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline.recOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline.unit OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline.β
D 37-54 OAI.NumberTheory.Transcendence.Schanuel.Cube.Device OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.J OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.Jpos OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.N OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.Npos OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.Tile OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.X OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.card OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.casesOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.hidden OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.indicator OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.live OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.mk OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.mk.noConfusion OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.noConfusion OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.rec OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.recOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.scaffold OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.tile OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.tiles
D 58-60 OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.place
D 62-87 OAI.NumberTheory.Transcendence.Schanuel.Cube.Good OAI.NumberTheory.Transcendence.Schanuel.Cube.Good.casesOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Good.lower OAI.NumberTheory.Transcendence.Schanuel.Cube.Good.mk OAI.NumberTheory.Transcendence.Schanuel.Cube.Good.rec OAI.NumberTheory.Transcendence.Schanuel.Cube.Good.recOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Good.rough OAI.NumberTheory.Transcendence.Schanuel.Cube.Good.sparse OAI.NumberTheory.Transcendence.Schanuel.Cube.Good.upper
D 89-97 OAI.NumberTheory.Transcendence.Schanuel.Cube.Square
D 99-104 OAI.NumberTheory.Transcendence.Schanuel.Cube.Amplification
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/Cube/Displacement.lean`

```text
D 16-27 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.F OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.axis OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.casesOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.g OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.geo OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.m OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.m_le OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.mk OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.mk.noConfusion OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.noConfusion OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.rec OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.recOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.span OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.tol OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.twice
D 35-35 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.tol_pos
D 37-40 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.m_pos
D 42-43 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.reach
D 45-46 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.err
D 48-49 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.pot
D 52-53 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.trend
D 55-94 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.reach_and_pot
D 96-98 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.progress
D 100-112 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.mean_progress
D 114-118 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.time
D 120-121 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.n_mul_time
D 125-126 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.y
D 128-130 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.loss
D 132-132 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.loss_nonneg
D 134-136 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.pair
D 138-138 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.pair_nonneg
D 140-144 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.pair_le
D 146-161 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.loss_step
D 163-164 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.lossBound
D 166-176 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.loss_avg
D 178-179 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.skew
D 182-192 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.skew_avg
D 194-215 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.skew_le
D 217-220 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.pairBound
D 222-239 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.pair_avg
D 241-243 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.bill
D 245-247 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.loss_le_bill
D 249-250 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.bill_nonneg
D 252-258 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.pair_le_bill
D 260-261 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.billBound
D 263-266 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.bill_avg
D 268-270 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.continuous_billBound
D 272-280 OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame.billBound_zero
D 299-299 OAI.NumberTheory.Transcendence.Schanuel.Cube.Mesh
D 301-302 OAI.NumberTheory.Transcendence.Schanuel.Cube.mid
D 304-308 OAI.NumberTheory.Transcendence.Schanuel.Cube.Axis
D 310-314 OAI.NumberTheory.Transcendence.Schanuel.Cube.Smooth
D 317-345 OAI.NumberTheory.Transcendence.Schanuel.Cube.halve
D 347-384 OAI.NumberTheory.Transcendence.Schanuel.Cube.descent
D 386-402 OAI.NumberTheory.Transcendence.Schanuel.Cube.smooth
D 405-409 OAI.NumberTheory.Transcendence.Schanuel.Cube.Axis.fine
D 419-420 OAI.NumberTheory.Transcendence.Schanuel.Cube.tol
D 422-425 OAI.NumberTheory.Transcendence.Schanuel.Cube.Net
D 427-428 OAI.NumberTheory.Transcendence.Schanuel.Cube.mark
D 430-430 OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.sq_le
D 432-432 OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.cube_le
D 436-438 OAI.NumberTheory.Transcendence.Schanuel.Cube.Net.bound
D 440-443 OAI.NumberTheory.Transcendence.Schanuel.Cube.le_tol
D 445-533 OAI.NumberTheory.Transcendence.Schanuel.Cube.Net.frame_aux
D 535-549 OAI.NumberTheory.Transcendence.Schanuel.Cube.Net.lower
D 551-562 OAI.NumberTheory.Transcendence.Schanuel.Cube.Net.upper
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/Cube/Geodesic.lean`

```text
D 17-27 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Geometry OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Geometry.casesOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Geometry.compact OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Geometry.mk OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Geometry.rec OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Geometry.recOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Geometry.stretch OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Geometry.wirelaws
D 29-32 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.geometry
D 34-35 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.pull_id
D 37-39 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.dist_pull
D 41-45 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.lift_obj
D 47-53 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.finite_source
D 57-74 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.proper
D 76-96 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.stretch
D 98-102 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.addSite
D 104-116 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.family
D 118-134 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.plane
D 136-146 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.space_of_segments
D 152-154 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.below OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.brecOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.casesOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.ctorElim OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.join OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.join.elim OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.join.noConfusion OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.leaf OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.leaf.elim OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.leaf.noConfusion OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.noConfusion OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.rec OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.recOn
D 158-160 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.Term.height
D 162-164 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.request
D 167-173 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.closed_request
D 175-189 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.extension
D 191-233 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.finiteRequests
D 235-245 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.terms
D 250-253 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.pull_le
D 255-258 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.pull_eq
D 260-279 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.realize
D 283-302 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.joint_finite
D 304-315 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.joint
D 317-323 OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.chord
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/Cube/Grid.lean`

```text
D 14-14 OAI.NumberTheory.Transcendence.Schanuel.Cube.Vec
D 16-18 OAI.NumberTheory.Transcendence.Schanuel.Cube.grid
D 20-21 OAI.NumberTheory.Transcendence.Schanuel.Cube.box
D 23-24 OAI.NumberTheory.Transcendence.Schanuel.Cube.step
D 28-28 OAI.NumberTheory.Transcendence.Schanuel.Cube.step_self
D 30-30 OAI.NumberTheory.Transcendence.Schanuel.Cube.step_of_ne
D 32-33 OAI.NumberTheory.Transcendence.Schanuel.Cube.step_le
D 35-37 OAI.NumberTheory.Transcendence.Schanuel.Cube.step_add
D 41-41 OAI.NumberTheory.Transcendence.Schanuel.Cube.mem_grid
D 43-43 OAI.NumberTheory.Transcendence.Schanuel.Cube.mem_box
D 45-45 OAI.NumberTheory.Transcendence.Schanuel.Cube.zero_grid
D 47-47 OAI.NumberTheory.Transcendence.Schanuel.Cube.grid_nonempty
D 49-49 OAI.NumberTheory.Transcendence.Schanuel.Cube.zero_box
D 51-52 OAI.NumberTheory.Transcendence.Schanuel.Cube.card_grid
D 54-55 OAI.NumberTheory.Transcendence.Schanuel.Cube.grid_box
D 57-58 OAI.NumberTheory.Transcendence.Schanuel.Cube.grid_unit_step
D 60-61 OAI.NumberTheory.Transcendence.Schanuel.Cube.box_add
D 67-84 OAI.NumberTheory.Transcendence.Schanuel.Cube.expect_reset
D 86-113 OAI.NumberTheory.Transcendence.Schanuel.Cube.expect_derivative_bound
D 121-122 OAI.NumberTheory.Transcendence.Schanuel.Cube.pos
D 124-124 OAI.NumberTheory.Transcendence.Schanuel.Cube.extent
D 126-126 OAI.NumberTheory.Transcendence.Schanuel.Cube.extent_nonneg
D 131-132 OAI.NumberTheory.Transcendence.Schanuel.Cube.pos_add
D 134-141 OAI.NumberTheory.Transcendence.Schanuel.Cube.pos_step
D 143-146 OAI.NumberTheory.Transcendence.Schanuel.Cube.dist_pos_step
D 148-155 OAI.NumberTheory.Transcendence.Schanuel.Cube.norm_pos
D 157-158 OAI.NumberTheory.Transcendence.Schanuel.Cube.norm_pos_self
D 160-163 OAI.NumberTheory.Transcendence.Schanuel.Cube.dist_pos_add
D 171-172 OAI.NumberTheory.Transcendence.Schanuel.Cube.cell
D 174-175 OAI.NumberTheory.Transcendence.Schanuel.Cube.cell_box
D 178-183 OAI.NumberTheory.Transcendence.Schanuel.Cube.cell_step
D 185-194 OAI.NumberTheory.Transcendence.Schanuel.Cube.cell_add
D 196-211 OAI.NumberTheory.Transcendence.Schanuel.Cube.cell_dist
D 217-221 OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.casesOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.mk OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.mk.noConfusion OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.n OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.noConfusion OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.pow OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.rec OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.recOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.two_le
D 225-226 OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.h
D 228-229 OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.side
D 231-232 OAI.NumberTheory.Transcendence.Schanuel.Cube.N
D 234-235 OAI.NumberTheory.Transcendence.Schanuel.Cube.L
D 237-238 OAI.NumberTheory.Transcendence.Schanuel.Cube.core
D 240-240 OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.pos
D 242-242 OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.pos_real
D 244-244 OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.one_le
D 246-246 OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.hpos
D 248-248 OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.h_le
D 250-250 OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.side_pos
D 252-252 OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.inv_side
D 254-254 OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.n_mul_h
D 256-256 OAI.NumberTheory.Transcendence.Schanuel.Cube.N_pos
D 258-261 OAI.NumberTheory.Transcendence.Schanuel.Cube.L_pow
D 263-263 OAI.NumberTheory.Transcendence.Schanuel.Cube.L_pos
D 265-265 OAI.NumberTheory.Transcendence.Schanuel.Cube.n_le_N
D 267-269 OAI.NumberTheory.Transcendence.Schanuel.Cube.twice_L_le
D 271-271 OAI.NumberTheory.Transcendence.Schanuel.Cube.core_le
D 273-276 OAI.NumberTheory.Transcendence.Schanuel.Cube.core_twice
D 283-285 OAI.NumberTheory.Transcendence.Schanuel.Cube.core_L
D 287-291 OAI.NumberTheory.Transcendence.Schanuel.Cube.L_div_N
D 293-295 OAI.NumberTheory.Transcendence.Schanuel.Cube.cell_div_N
D 297-300 OAI.NumberTheory.Transcendence.Schanuel.Cube.core_div_N
D 302-305 OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.of
D 307-308 OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.exists_ge
D 312-316 OAI.NumberTheory.Transcendence.Schanuel.Cube.Batch.tendsto_h
D 323-323 OAI.NumberTheory.Transcendence.Schanuel.Cube.BP
D 325-325 OAI.NumberTheory.Transcendence.Schanuel.Cube.boxZero
D 327-327 OAI.NumberTheory.Transcendence.Schanuel.Cube.boxPointNonempty
D 329-330 OAI.NumberTheory.Transcendence.Schanuel.Cube.clip
D 332-332 OAI.NumberTheory.Transcendence.Schanuel.Cube.val_clip
D 334-335 OAI.NumberTheory.Transcendence.Schanuel.Cube.clip_val
D 338-338 OAI.NumberTheory.Transcendence.Schanuel.Cube.Cell
D 339-339 OAI.NumberTheory.Transcendence.Schanuel.Cube.Corner
D 340-340 OAI.NumberTheory.Transcendence.Schanuel.Cube.Boundary
D 341-341 OAI.NumberTheory.Transcendence.Schanuel.Cube.Hidden
D 342-342 OAI.NumberTheory.Transcendence.Schanuel.Cube.Tile
D 343-343 OAI.NumberTheory.Transcendence.Schanuel.Cube.Sites
D 346-346 OAI.NumberTheory.Transcendence.Schanuel.Cube.anchor
D 348-348 OAI.NumberTheory.Transcendence.Schanuel.Cube.far
D 350-354 OAI.NumberTheory.Transcendence.Schanuel.Cube.refPos
D 358-360 OAI.NumberTheory.Transcendence.Schanuel.Cube.ref_anchor
D 362-365 OAI.NumberTheory.Transcendence.Schanuel.Cube.ref_unit
D 367-369 OAI.NumberTheory.Transcendence.Schanuel.Cube.pins
D 371-372 OAI.NumberTheory.Transcendence.Schanuel.Cube.pins_zero
D 374-375 OAI.NumberTheory.Transcendence.Schanuel.Cube.pins_mem
D 377-378 OAI.NumberTheory.Transcendence.Schanuel.Cube.cell_plus
D 380-383 OAI.NumberTheory.Transcendence.Schanuel.Cube.ref_pins
D 385-386 OAI.NumberTheory.Transcendence.Schanuel.Cube.Posts
D 388-391 OAI.NumberTheory.Transcendence.Schanuel.Cube.span
D 393-395 OAI.NumberTheory.Transcendence.Schanuel.Cube.place
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/Cube/Plane.lean`

```text
D 17-20 OAI.NumberTheory.Transcendence.Schanuel.Cube.Base OAI.NumberTheory.Transcendence.Schanuel.Cube.Base.casesOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Base.dist OAI.NumberTheory.Transcendence.Schanuel.Cube.Base.minimal OAI.NumberTheory.Transcendence.Schanuel.Cube.Base.mk OAI.NumberTheory.Transcendence.Schanuel.Cube.Base.rec OAI.NumberTheory.Transcendence.Schanuel.Cube.Base.recOn
D 22-24 OAI.NumberTheory.Transcendence.Schanuel.Cube.Homog
D 26-40 OAI.NumberTheory.Transcendence.Schanuel.Cube.minimal
D 42-43 OAI.NumberTheory.Transcendence.Schanuel.Cube.compact_plane
D 45-47 OAI.NumberTheory.Transcendence.Schanuel.Cube.base
D 49-52 OAI.NumberTheory.Transcendence.Schanuel.Cube.Homog.place
D 54-55 OAI.NumberTheory.Transcendence.Schanuel.Cube.zoom
D 57-61 OAI.NumberTheory.Transcendence.Schanuel.Cube.zoom_d
D 66-74 OAI.NumberTheory.Transcendence.Schanuel.Cube.convex
D 76-81 OAI.NumberTheory.Transcendence.Schanuel.Cube.zoom_le
D 84-97 OAI.NumberTheory.Transcendence.Schanuel.Cube.homogeneous
D 99-100 OAI.NumberTheory.Transcendence.Schanuel.Cube.Base.homog
D 102-109 OAI.NumberTheory.Transcendence.Schanuel.Cube.Homog.add
D 115-119 OAI.NumberTheory.Transcendence.Schanuel.Cube.base_edge
D 121-143 OAI.NumberTheory.Transcendence.Schanuel.Cube.extends_homog
D 145-174 OAI.NumberTheory.Transcendence.Schanuel.Cube.Base.profile
D 178-185 OAI.NumberTheory.Transcendence.Schanuel.Cube.Certified
D 187-228 OAI.NumberTheory.Transcendence.Schanuel.Cube.compactness
D 230-258 OAI.NumberTheory.Transcendence.Schanuel.Cube.Base.certified
D 264-265 OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.reindex
D 267-269 OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.place_map
D 271-294 OAI.NumberTheory.Transcendence.Schanuel.Cube.Good.reindex
D 296-307 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.H OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.L OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.T OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.base OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.casesOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.cert OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.le OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.mk OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.mk.noConfusion OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.noConfusion OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.pos OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.rec OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.recOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.target OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.v OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.η
D 309-310 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Won
D 312-326 OAI.NumberTheory.Transcendence.Schanuel.Cube.reduction
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/Cube/Scaffold.lean`

```text
D 29-30 OAI.NumberTheory.Transcendence.Schanuel.Cube.J
D 32-33 OAI.NumberTheory.Transcendence.Schanuel.Cube.budget
D 35-35 OAI.NumberTheory.Transcendence.Schanuel.Cube.J_pos
D 37-39 OAI.NumberTheory.Transcendence.Schanuel.Cube.tiles
D 41-42 OAI.NumberTheory.Transcendence.Schanuel.Cube.Slots
D 46-47 OAI.NumberTheory.Transcendence.Schanuel.Cube.scaffold
D 49-60 OAI.NumberTheory.Transcendence.Schanuel.Cube.support
D 62-72 OAI.NumberTheory.Transcendence.Schanuel.Cube.sparse
D 74-88 OAI.NumberTheory.Transcendence.Schanuel.Cube.device
D 92-94 OAI.NumberTheory.Transcendence.Schanuel.Cube.baseline
D 96-97 OAI.NumberTheory.Transcendence.Schanuel.Cube.baseline_nonneg
D 99-100 OAI.NumberTheory.Transcendence.Schanuel.Cube.continuous_baseline
D 102-111 OAI.NumberTheory.Transcendence.Schanuel.Cube.expense
D 113-118 OAI.NumberTheory.Transcendence.Schanuel.Cube.expense_le
D 120-125 OAI.NumberTheory.Transcendence.Schanuel.Cube.pins_le
D 127-131 OAI.NumberTheory.Transcendence.Schanuel.Cube.expense_ge
D 133-140 OAI.NumberTheory.Transcendence.Schanuel.Cube.width_gap
D 142-169 OAI.NumberTheory.Transcendence.Schanuel.Cube.rough
D 175-175 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.price
D 177-177 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.ref
D 179-183 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Near OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Near.casesOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Near.estimate OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Near.mk OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Near.pairs OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Near.rec OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Near.recOn OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Near.remote
D 185-190 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.ref_remote
D 192-195 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.eventually_abs
D 197-210 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.nhds
D 212-220 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.outline
D 222-224 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.allowance
D 226-229 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.allowance_nonneg
D 233-243 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Near.pins_bound
D 245-255 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Near.close
D 257-261 OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Near.net
D 267-268 OAI.NumberTheory.Transcendence.Schanuel.Cube.stencil
D 272-274 OAI.NumberTheory.Transcendence.Schanuel.Cube.fill
D 276-281 OAI.NumberTheory.Transcendence.Schanuel.Cube.tile_fill
D 287-310 OAI.NumberTheory.Transcendence.Schanuel.Cube.Smooth.sum
D 313-315 OAI.NumberTheory.Transcendence.Schanuel.Cube.boundary_fill
D 317-344 OAI.NumberTheory.Transcendence.Schanuel.Cube.Smooth.expense
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Amplification.lean`

```text
D 27-61 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.bond_sparse
D 63-64 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.grid
D 66-67 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.placed
D 69-71 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.grid_live
D 73-79 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.grid_price
D 86-98 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.lower
D 100-117 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.rates
D 119-165 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.upper
D 173-219 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.grid_finance
D 221-236 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.fence_square
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Boundary.lean`

```text
D 26-40 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.separate_of_lt
D 42-50 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.separate
D 52-86 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.penalty
D 90-91 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.ruler
D 93-94 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.ruler_pay
D 96-97 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.width_cont
D 99-105 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.BoundaryBound
D 111-125 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.BoundaryBound.unscale
D 129-142 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.BoundaryBound.all
D 146-150 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.compact_slice
D 153-162 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.seed_coupon
D 164-202 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.coupons
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Comparison.lean`

```text
D 21-29 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PriceComparison
D 31-32 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Finance
D 36-44 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.crude
D 50-61 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Finance.pow
D 63-75 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Finance.credit
D 77-80 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Finance.spectator
D 84-100 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Finance.buy
D 102-114 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Finance.tx
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Defect.lean`

```text
D 20-33 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PriceDefect OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PriceDefect.bond OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PriceDefect.casesOn OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PriceDefect.live OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PriceDefect.mk OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PriceDefect.mk.noConfusion OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PriceDefect.noConfusion OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PriceDefect.nonneg OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PriceDefect.rec OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PriceDefect.recOn OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PriceDefect.slope OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PriceDefect.tests OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PriceDefect.tile
D 37-65 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.discount_binary
D 68-83 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.cost_other
D 87-94 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.FiniteObstruction
D 97-101 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.eventually_large
D 104-111 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.fits_shift
D 113-161 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.fence_of_no_discount
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Existence.lean`

```text
D 19-23 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.HeightObstruction.of_estimates
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Expansion.lean`

```text
D 30-57 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalBound.sum
D 59-66 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.DyadicBound.prod
D 68-77 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalBound.pi
D 79-81 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.AtMost
D 88-89 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.AtMost.mono
D 91-95 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.AtMost.prod
D 97-102 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.AtMost.pi
D 106-119 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.AtMost.sum
D 122-129 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.tally
D 132-137 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.fiber_le
D 139-181 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PowerBound.binary
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/FiniteGeneration.lean`

```text
D 20-26 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.cut
D 28-68 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.fg_cut
D 72-78 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Batch OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Batch.casesOn OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Batch.mk OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Batch.mono OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Batch.mul OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Batch.one OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Batch.rec OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Batch.recOn
D 85-93 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Batch.pow
D 95-103 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Batch.allpowers
D 105-126 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Batch.uniformly_finset
D 128-142 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Batch.uniformly
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Local.lean`

```text
D 22-23 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalIndex
D 25-27 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.DyadicBound
D 33-35 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.DyadicBound.mono
D 37-38 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.DyadicBound.zero
D 40-41 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.DyadicBound.of_int
D 43-45 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.DyadicBound.neg
D 49-56 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.DyadicBound.mul
D 58-65 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.DyadicBound.at_floor
D 67-72 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.DyadicBound.add
D 74-81 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.DyadicBound.sum
D 83-99 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.DyadicBound.int_floor
D 107-109 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.tax
D 111-115 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.tax_const
D 117-122 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.tax_add
D 124-127 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.tax_scale
D 129-131 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.tax_neg_iff
D 133-141 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.prod_lb
D 143-159 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.exit_zero
D 165-165 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.two_add
D 167-168 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.two_mono
D 170-174 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalBound
D 185-188 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalBound.neg
D 190-195 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalBound.mono
D 197-202 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalBound.comap
D 204-208 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalBound.entry
D 212-221 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalBound.prod
D 223-234 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalBound.add
D 238-239 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.IntegralEntries
D 242-243 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.IntegralEntries.prod
D 245-247 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.solid_dot
D 250-260 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.clear
D 263-264 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.IntegralEntries.pow
D 266-276 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.IntegralEntries.fits
D 278-281 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalBound.unit
D 283-296 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalBound.pow
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Obstruction.lean`

```text
D 12-15 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.HeightObstruction
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Plane.lean`

```text
D 21-44 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.fence_plane
D 46-89 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.height_of_fence
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Powers.lean`

```text
D 22-24 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.charge
D 26-27 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.charge_nonneg
D 29-31 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.charge_add
D 33-35 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.two_charge
D 38-41 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.eventually_charge_le
D 43-44 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.act
D 49-51 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.entry_act
D 53-57 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.fits_act_none
D 60-66 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.fits_scaled
D 71-145 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.liquid_of_tintable
D 147-169 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.liquid_power
D 175-179 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.WeightedPrices OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.WeightedPrices.casesOn OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.WeightedPrices.mk OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.WeightedPrices.mk.noConfusion OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.WeightedPrices.noConfusion OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.WeightedPrices.nonneg OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.WeightedPrices.price OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.WeightedPrices.rec OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.WeightedPrices.recOn OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.WeightedPrices.slope
D 183-185 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.WeightedPrices.within
D 187-195 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PowerBound
D 203-209 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PowerBound.mono
D 211-215 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PowerBound.res
D 217-223 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PowerBound.via_obj
D 225-241 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PowerBound.mul
D 243-252 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PowerBound.of_fits
D 254-257 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PowerBound.one
D 259-267 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PowerBound.prod
D 277-299 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PowerBound.crude
D 301-318 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PowerBound.liquidity_core
D 320-327 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PowerBound.liquid
D 330-343 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PowerBound.liquid_pow
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Signs.lean`

```text
D 15-22 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.SignExpansion
D 27-60 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.tintSign
D 62-96 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.tintMask
D 98-103 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.tint_atom
D 107-136 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.SignExpansion.prod
D 138-143 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.SignExpansion.pull
D 145-151 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.tint_subsingleton
D 153-171 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.tint_pi
D 173-179 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.tint
D 183-232 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.mask_pow
D 234-244 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.tint_pow
D 246-294 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.benign_power
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Span.lean`

```text
D 21-22 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.WeightTest
D 24-32 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalExpansion
D 34-41 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.SpanBound
D 43-46 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.HasSpanBound
D 53-59 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalExpansion.mono
D 61-65 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalExpansion.trivial
D 67-89 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalExpansion.prod
D 91-99 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalExpansion.comap
D 105-107 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.SpanBound.zero
D 109-113 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.SpanBound.mono
D 115-130 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.SpanBound.prod
D 132-137 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.SpanBound.comap
D 139-146 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.SpanBound.liquid
D 154-156 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.HasSpanBound.mono
D 158-161 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.HasSpanBound.zero
D 163-168 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.HasSpanBound.one
D 170-181 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.HasSpanBound.mul
D 191-203 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalExpansion.finite_mono
D 205-212 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.HasSpanBound.finite_mono
D 220-293 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.LocalExpansion.exit
D 295-321 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.SpanBound.exit
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/UniformBounds.lean`

```text
D 24-26 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.UniformBound
D 33-35 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.UniformBound.singleton
D 37-39 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.UniformBound.mono
D 41-44 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.UniformBound.mul
D 46-54 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.UniformBound.pow
D 56-72 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.UniformBound.pad
D 76-114 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.engine
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Weights.lean`

```text
D 21-22 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.GradedTensor
D 26-27 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.issue
D 29-46 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.WeightedPrices.bank
D 48-50 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.issues
D 54-56 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.reserve
D 58-61 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Cashable
D 63-77 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.batch
D 81-93 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.cash
D 95-127 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.stock
D 130-159 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.withdraw
D 161-193 OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.redeem
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Basic.lean`

```text
D 23-25 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.ShortEntry
D 27-35 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tests
D 37-41 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.DualBound
D 43-44 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Alpha
D 46-49 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Words
D 51-53 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Packets
D 55-59 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticSpan
D 61-66 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder
D 68-69 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Live
D 71-78 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.IsPrice OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.IsPrice.casesOn OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.IsPrice.mk OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.IsPrice.mul OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.IsPrice.nonneg OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.IsPrice.rec OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.IsPrice.recOn OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.IsPrice.res OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.IsPrice.tx OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.IsPrice.zero
D 80-81 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price
E 83-83 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.instCoeFunPriceForallObjReal
D 84-84 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.instTopologicalSpacePrice
D 90-91 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ext OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ext_iff
D 93-93 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.spec
D 95-95 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.zero
D 97-97 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.nonneg
D 99-99 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.mul
D 101-101 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.res
D 103-103 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.tx
D 105-107 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.one
D 109-114 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.mul_le
D 116-122 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pow
D 124-131 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.prod
D 133-138 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.prod_le
D 140-141 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d
D 143-144 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.width
D 146-147 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ρ
D 149-149 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.nonneg_ρ
D 151-151 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ρ_zero
D 153-153 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ρ_of
D 157-163 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ρ_mul
D 165-169 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ρ_res
D 171-171 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ρ_one
D 173-175 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ρ_prod
D 181-187 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder.map
D 189-191 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Live.map
D 193-207 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pull
D 209-210 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pull_apply
D 212-215 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pull_comp
D 221-223 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d_pull
D 225-228 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.width_pull
D 230-240 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.scale
D 242-242 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.scale_apply
D 244-244 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d_scale
D 246-247 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.width_scale
D 249-257 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.instZero
D 259-259 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.zero_apply
D 265-266 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.continuous_val
D 268-269 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.continuous_eval
D 271-273 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.continuous_of
D 275-276 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.continuous_pull
D 278-279 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.continuous_d
D 281-281 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.instT2Space
D 283-310 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.closed
D 312-321 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.compact_of
D 327-423 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.casesOn OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.colocate OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.compact OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.compare OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.cost OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.d_width OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.label OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.lift OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.mk OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.move OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.plane OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.profile OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.rec OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.recOn OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.splice OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.stretch OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.summation OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.width_mono OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.width_star OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.wire OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.wirelaws
D 436-451 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.buy_of_prices
D 473-473 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d_nonneg
D 476-476 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.width_nonneg
D 478-488 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.add_le
D 492-496 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.obj_motion
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Composition.lean`

```text
D 27-31 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Rate
D 33-39 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Elastic
D 41-53 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Elastic.empty
D 55-77 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Elastic.union
D 79-105 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Rate.elastic
D 107-127 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.elastic_of
D 129-181 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.rate_multiples
D 183-200 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.rate_splice
D 202-206 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Rate.mono
D 208-215 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Single.rate
D 217-218 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.rate_zero
D 220-230 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.rate_of_exact
D 232-240 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Rate.substitute
D 244-252 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.buy_iff
D 254-254 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticSpan.zero
D 256-257 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticSpan.mono
D 259-264 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticSpan.res
D 266-268 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.pad
D 270-273 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.words_pad
D 275-286 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticSpan.padded
D 288-292 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticSpan.substitute
D 294-307 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.splice
D 311-312 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Live.mono
D 316-316 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Live.singleton
D 318-319 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Live.mul
D 321-322 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Live.pow
D 324-325 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Dominated
D 327-331 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Dominated.map
D 333-334 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Dominated.of_sub
D 336-345 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Dominated.pow
D 347-351 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Dominated.tx
D 353-353 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder.of_sub
D 355-356 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder.smaller
D 358-361 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder.pow
D 363-368 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder.run
D 370-371 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder.buy
D 373-383 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder.trans
D 385-393 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder.mul_left
D 395-396 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder.mul_right
D 398-400 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder.mul
D 402-417 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.mem_union_pow
D 419-425 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder.union
D 429-434 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Supplied
D 446-449 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Supplied.of_mem
D 451-464 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Supplied.mul
D 466-473 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Supplied.pow
D 475-478 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Supplied.map
D 480-493 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Supplied.res
D 495-502 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Supplied.single
D 504-515 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Supplied.overhead
D 519-544 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.tx_of_exact
D 548-603 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder.of_iterates
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Duality.lean`

```text
D 26-28 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.ShortEntry.mono
D 30-33 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.ShortEntry.mul
D 35-35 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.ShortEntry.one
D 37-38 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.ShortEntry.zero
D 40-41 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.ShortEntry.int
D 43-52 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.ShortEntry.sum
D 61-63 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.DualBound.tests
D 65-67 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tests.zero
D 69-73 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.DualBound.zero
D 75-86 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tests.of_family
D 88-111 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tests.ticket
D 117-118 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.DualBound.refl
D 120-126 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.DualBound.mono
D 128-147 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.DualBound.prune
D 149-152 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tests.mono
D 154-171 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tests.trans
D 173-177 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.DualBound.trans
D 179-191 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tests.of_sum
D 210-211 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.word_single
D 213-218 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.word_mul
D 220-221 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.word_one
D 228-230 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.words_mul
D 232-234 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.words_mono
D 236-247 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.word_induction
D 259-261 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Alpha.generators
D 263-264 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Alpha.generators_finite
D 266-279 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.words_iff
D 281-287 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.words_zero
D 289-293 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.words_empty
D 295-303 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.word_union
D 305-314 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.word_singleton
D 322-323 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Packets.mono
D 331-333 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.Light
D 335-336 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.Light
D 340-348 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.light_obj
D 350-352 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.Light.mono
D 357-361 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.Light.one
D 363-372 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.Light.mul
D 374-379 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.Light.pow
D 382-403 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.exists_light
D 405-421 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.pierce
D 423-453 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.DualBound.mul
D 455-469 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.words_light
D 475-478 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Single
D 480-482 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Complete
D 488-490 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Single.mono
D 495-496 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Single.zero
D 498-500 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Single.atom
D 526-541 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Single.powers
D 543-551 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Single.of_finite
D 553-561 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Single.of_sum
D 565-577 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.complete_of_basis
D 579-586 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Live.complete
D 590-593 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.leftInverse_map
D 595-596 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Alpha.pre
D 598-602 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Alpha.finite_pre
D 604-622 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.word_unmap
D 624-632 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.DualBound.unmap
D 634-639 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.DualBound.word_unmap
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Extension.lean`

```text
D 25-35 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticSpan.unmap
D 37-73 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder.retract
D 75-100 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.balance
D 110-115 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.some_le_average
D 119-167 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.stretch_bound
D 169-208 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.stretch_finite
D 212-219 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.stretch
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Labels.lean`

```text
D 29-53 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.label_drop
D 55-64 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.label_inj
D 66-72 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.label_le_bits
D 74-80 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.edge_label
D 82-87 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.edge_symm
D 92-92 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.bits_two
D 98-100 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.width_mono
D 102-107 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d_width
D 109-110 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d_symm
D 112-138 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.label
D 140-143 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.edge
D 149-164 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.select
D 166-179 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.format
D 181-189 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.cost
D 193-194 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.coin
D 200-200 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.coin_ne
D 202-214 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.coin_large
D 216-219 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.coin_unit
D 221-226 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder.of_prices
D 236-258 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.relay
D 263-271 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.relay_cost
D 273-274 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pure_cost
D 276-283 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.colocate
D 285-294 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.width_star
D 296-313 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.move
D 315-321 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.empty_sites
D 323-335 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.bound
D 337-345 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.compact
D 347-363 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ultralimit
D 372-413 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.tx_sum
D 418-435 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.sum_hit
D 437-445 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.summation
D 447-457 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ρ_sum
D 463-488 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.profile
D 493-510 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.logPrice
D 512-525 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.complex_laws
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Mask.lean`

```text
D 29-33 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask
D 35-37 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask.res
D 39-48 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.mask_basis
D 50-55 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Receives
D 60-66 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Receives.complete
D 70-106 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.rate_mask
D 108-116 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticSpan.mask
D 127-136 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.unbase
D 138-141 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.ShortEntry.base
D 143-158 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.DualBound.unbase
D 160-171 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask.unbase
D 173-175 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.base_power
D 179-179 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.basePkt
D 181-193 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.receives_base
D 195-205 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.words_base
D 207-209 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Live.base
D 211-222 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticSpan.unbase
D 224-241 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder.unbase
D 243-249 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.base
D 251-253 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.base_single
D 255-260 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.base_label
D 262-267 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.base_edge
D 269-273 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.base_coin
D 275-284 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.extend_finite
D 286-308 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.glue
D 310-314 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.extended_d
D 316-339 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.extend_field
D 341-346 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.wirelaws
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Menu.lean`

```text
D 27-30 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.carrier OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.casesOn OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.finite' OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.live' OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mk OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mk.noConfusion OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.noConfusion OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.rec OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.recOn
D 36-38 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj
D 44-44 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.finite
D 46-46 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.live
D 48-49 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.nonempty
D 51-51 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem
D 52-52 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem
D 54-54 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instPartialOrder
D 55-56 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instMax
D 57-58 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSemilatticeSup
D 60-60 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.le_iff
D 68-69 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.single
E 71-71 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_single
D 73-73 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_single
D 75-75 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instOne
D 76-77 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instMul
D 79-83 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.finite_pow
D 85-86 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instPowNat
D 88-89 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instCommMonoid
D 91-92 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSupDistrib
D 99-100 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_pow
D 101-102 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mul_mem
D 103-104 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.pow_mem
D 110-112 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.single_mul
D 114-121 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.map
D 126-127 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_map
D 136-137 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.R
D 139-146 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.compatible
D 152-154 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay
D 156-157 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_continuous
D 161-162 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_le
D 164-165 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.le_pay
D 167-174 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_achieve
D 176-179 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_single
D 181-182 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_nonneg
D 184-190 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_le_pay
D 192-194 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_tx
D 196-197 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_mono
D 199-207 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_mul
D 209-214 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_sup
D 216-217 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.tropical
D 219-219 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_one
D 221-222 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_pow
D 228-235 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_pull
D 237-244 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_scale
D 246-248 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_zero
D 250-254 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ext_pay
D 268-270 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.single_le
D 272-292 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.achieve
D 296-336 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.of_tropical
D 338-345 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.compare_of_unit
D 359-367 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_sup'
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Square.lean`

```text
D 34-34 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.S
D 36-38 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.put
D 40-40 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.bridge
D 41-41 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.Side₁
D 42-42 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.Side₂
D 43-43 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.diagonal
D 44-44 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.cross
D 46-46 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.stock
D 48-56 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.distdata
D 58-58 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.bridge_ne
D 60-61 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.live
D 63-76 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.buy
D 78-79 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.Cheap
D 81-83 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.cheap_res
D 85-89 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.Safe
D 93-102 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.safe
D 104-120 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.Safe.mul
D 122-128 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.Safe.one
D 130-142 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.Safe.mask
D 144-144 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.bit
D 146-158 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.safe_bridge
D 160-161 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.SafeAt
D 163-164 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.safeAt_mul
D 166-167 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.safeAt_one
D 169-184 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.stocked
D 186-186 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.alphabet
D 188-193 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.receives
D 195-196 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.safe_word
D 198-198 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.X
D 199-199 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.I
D 200-200 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.layout
D 201-201 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.Y
D 202-202 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.Yn
D 206-209 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.bitsI
D 211-213 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.cardI
D 215-221 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.target
D 223-227 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.YnQ
D 229-232 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.YnC
D 234-243 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.width
D 245-246 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.GoodSpace
D 248-251 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.gap
D 253-274 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.far
D 276-303 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.needle
D 305-334 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square.nonTree
D 338-344 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.plane
D 346-364 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.of_estimates
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Tensor.lean`

```text
D 17-22 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.X OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.casesOn OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.finite OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.lay OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.mk OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.mk.noConfusion OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.noConfusion OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.rec OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.recOn OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.val
D 30-30 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.of
D 32-33 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.Iso
D 35-35 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.Iso.refl
D 37-39 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.Iso.symm
D 41-44 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.Iso.trans
D 46-48 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.Iso.zero
D 50-50 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.Rel
D 52-53 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.Rel.zero
D 55-55 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.Rel.refl
D 56-56 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.Rel.symm
D 57-60 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.Rel.trans
D 62-63 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.isoSetoid
D 67-68 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj
D 70-70 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.obj
D 72-73 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.obj_eq
D 75-78 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.induct
D 80-81 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.exists_rep
D 85-86 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.one
D 88-89 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.prod
D 91-95 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.prod_zero_left
D 97-101 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.prod_zero_right
D 103-103 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.instOneObj
D 105-114 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.instMulObj
D 116-116 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.one_obj
D 118-118 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.prod_obj
D 120-141 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.instCommMonoidObj
D 145-146 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.pi
D 148-162 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.pi_obj
D 164-164 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.power
D 166-167 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.power_obj
D 171-172 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.map
D 174-176 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.map_prod
D 178-182 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.map_one
D 184-186 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.map_map
D 188-189 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.map_id
D 191-193 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.Iso.map
D 197-198 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.zero
D 200-200 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.instZeroObj
D 202-202 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.zero_obj
D 204-206 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.obj_zero
D 208-208 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.obj_ne
D 210-212 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.exists_ne
D 214-215 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.iso_of
D 217-223 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.instCommMonoidWithZeroObj
D 225-226 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.instNontrivialObj
D 228-236 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.map
D 238-239 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.map_obj
D 241-244 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.map_map
D 246-248 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.map_id
D 250-258 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.instNoZeroDivisorsObj
D 260-262 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.map_eq_zero
D 266-270 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.res_zero
D 272-277 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.Rel.res
D 281-288 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.Res
D 292-292 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.res_obj
D 294-296 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.Res.refl
D 298-300 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.Res.trans
D 302-305 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.Res.zero
D 307-311 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.Res.mul
D 313-318 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.Res.ne
D 320-328 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.Res.pure
D 330-331 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.Res.one
D 333-336 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.Res.map
D 338-341 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.Res.pow
D 354-354 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.supp
D 356-356 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.supp_zero
D 358-367 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.supp_obj
D 369-372 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.supp_obj_le
D 374-376 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.finite_supp
D 378-388 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.supp_mul
D 390-393 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.supp_of_dvd
D 395-400 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.supp_map
D 402-407 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.map_congr
D 417-418 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.edge
D 420-425 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.edge_ne
D 429-432 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.map_edge
D 454-455 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.label
D 457-462 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.label_ne
D 464-468 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.map_label
D 470-478 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.label_pow
D 486-487 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.base
D 489-495 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.base_obj_zero
D 497-511 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.base
D 513-513 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.base_obj
D 515-520 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.Res.base
D 522-525 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.base_eq_zero
D 527-530 OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.map_base
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/CompactSelection.lean`

```text
D 23-29 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ScoreSystem OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ScoreSystem.base OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ScoreSystem.casesOn OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ScoreSystem.compose OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ScoreSystem.mk OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ScoreSystem.mk.noConfusion OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ScoreSystem.noConfusion OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ScoreSystem.rec OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ScoreSystem.recOn OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ScoreSystem.score OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ScoreSystem.shift OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ScoreSystem.stable OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ScoreSystem.win
D 35-40 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ScoreSystem.ScoreApprox
D 42-44 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ScoreSystem.score_approx
D 46-61 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ScoreSystem.add
D 65-75 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ScoreSystem.pick
D 77-82 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ScoreSystem.penalties
D 84-103 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ScoreSystem.saturate
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/Defs.lean`

```text
D 17-18 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.eu
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/Eigenvector.lean`

```text
D 38-49 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.act OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.add OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.bound OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.casesOn OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.closed OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.commute OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.e OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.mk OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.mk.noConfusion OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.noConfusion OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.nonneg OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.ok OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.rec OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.recOn OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.shift OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.smul OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.unit
D 55-55 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.slice
D 57-62 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.compact
D 64-66 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.half
D 68-68 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.split
D 70-71 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.closed_half
D 73-74 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.closed_split
D 76-76 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.keeps
D 78-82 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.keeps_smul
D 84-87 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.keeps_add
D 89-93 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.keeps_shift
D 95-96 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.growth
D 98-185 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.step
D 187-208 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.split_to_mul
D 210-249 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Extract.find
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/Height.lean`

```text
D 21-24 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.DyadicNormBound
D 26-38 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Height
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/Move.lean`

```text
D 14-16 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ice
```

### `vendor/OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/Operator.lean`

```text
D 21-21 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.eu_nonneg
D 37-38 OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.eu_sq
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/Batcher.lean`

```text
D 38-39 OAI.NumberTheory.Transcendence.Batcher.Wires
D 41-42 OAI.NumberTheory.Transcendence.Batcher.double_width
D 44-46 OAI.NumberTheory.Transcendence.Batcher.lo
D 48-50 OAI.NumberTheory.Transcendence.Batcher.hi
D 52-55 OAI.NumberTheory.Transcendence.Batcher.join
D 57-58 OAI.NumberTheory.Transcendence.Batcher.lo_join
D 60-61 OAI.NumberTheory.Transcendence.Batcher.hi_join
D 63-70 OAI.NumberTheory.Transcendence.Batcher.join_lo_hi
D 72-75 OAI.NumberTheory.Transcendence.Batcher.eq_of_halves
D 79-80 OAI.NumberTheory.Transcendence.Batcher.lower
D 82-83 OAI.NumberTheory.Transcendence.Batcher.upper
D 85-90 OAI.NumberTheory.Transcendence.Batcher.merge
D 92-95 OAI.NumberTheory.Transcendence.Batcher.sort
D 102-106 OAI.NumberTheory.Transcendence.Batcher.map_join
D 108-116 OAI.NumberTheory.Transcendence.Batcher.merge_map
D 118-125 OAI.NumberTheory.Transcendence.Batcher.sort_map
D 142-150 OAI.NumberTheory.Transcendence.Batcher.ofFn_join
D 152-154 OAI.NumberTheory.Transcendence.Batcher.ofFn_halves
D 158-176 OAI.NumberTheory.Transcendence.Batcher.compare_perm
D 178-185 OAI.NumberTheory.Transcendence.Batcher.merge_perm
D 187-196 OAI.NumberTheory.Transcendence.Batcher.sort_perm
D 210-211 OAI.NumberTheory.Transcendence.Batcher.pulse
D 213-233 OAI.NumberTheory.Transcendence.Batcher.opposite_residues
D 235-243 OAI.NumberTheory.Transcendence.Batcher.pulse_and
D 245-254 OAI.NumberTheory.Transcendence.Batcher.pulse_or
D 256-269 OAI.NumberTheory.Transcendence.Batcher.pulse_of_segments
D 285-286 OAI.NumberTheory.Transcendence.Batcher.width_succ
D 288-288 OAI.NumberTheory.Transcendence.Batcher.pulseBlock
D 290-292 OAI.NumberTheory.Transcendence.Batcher.orderedBits
D 294-294 OAI.NumberTheory.Transcendence.Batcher.min_bool
D 295-295 OAI.NumberTheory.Transcendence.Batcher.max_bool
D 297-303 OAI.NumberTheory.Transcendence.Batcher.splitMin
D 305-311 OAI.NumberTheory.Transcendence.Batcher.splitMax
D 313-332 OAI.NumberTheory.Transcendence.Batcher.merge_pulse
D 334-345 OAI.NumberTheory.Transcendence.Batcher.bits_join_pulse
D 347-364 OAI.NumberTheory.Transcendence.Batcher.sort_bits
D 366-369 OAI.NumberTheory.Transcendence.Batcher.cut_mono
D 371-382 OAI.NumberTheory.Transcendence.Batcher.sort_monotone
D 410-411 OAI.NumberTheory.Transcendence.Batcher.partner
D 413-414 OAI.NumberTheory.Transcendence.Batcher.partner_partner
D 421-423 OAI.NumberTheory.Transcendence.Batcher.partner_lt
D 425-432 OAI.NumberTheory.Transcendence.Batcher.partner_split
D 434-439 OAI.NumberTheory.Transcendence.Batcher.partner_local
D 441-446 OAI.NumberTheory.Transcendence.Batcher.partner_cross
D 448-450 OAI.NumberTheory.Transcendence.Batcher.partner_lo
D 452-454 OAI.NumberTheory.Transcendence.Batcher.partner_hi
D 471-472 OAI.NumberTheory.Transcendence.Batcher.block
D 474-476 OAI.NumberTheory.Transcendence.Batcher.leftBase
D 478-480 OAI.NumberTheory.Transcendence.Batcher.rightBase
D 482-485 OAI.NumberTheory.Transcendence.Batcher.lo_block
D 487-492 OAI.NumberTheory.Transcendence.Batcher.hi_block
D 496-500 OAI.NumberTheory.Transcendence.Batcher.comparatorLayer
D 502-505 OAI.NumberTheory.Transcendence.Batcher.runStrides
D 507-516 OAI.NumberTheory.Transcendence.Batcher.stride_left
D 518-528 OAI.NumberTheory.Transcendence.Batcher.stride_right
D 530-553 OAI.NumberTheory.Transcendence.Batcher.block_runStrides
D 555-556 OAI.NumberTheory.Transcendence.Batcher.phaseDirection
D 558-560 OAI.NumberTheory.Transcendence.Batcher.phaseDirection_block
D 562-566 OAI.NumberTheory.Transcendence.Batcher.runPhases
D 568-577 OAI.NumberTheory.Transcendence.Batcher.block_runPhases
D 583-584 OAI.NumberTheory.Transcendence.Batcher.phaseDirection_eq
D 586-597 OAI.NumberTheory.Transcendence.Batcher.lt_partner_iff
D 601-607 OAI.NumberTheory.Transcendence.Batcher.comparatorLayer_eq
D 609-611 OAI.NumberTheory.Transcendence.Batcher.Layer OAI.NumberTheory.Transcendence.Batcher.Layer.a OAI.NumberTheory.Transcendence.Batcher.Layer.casesOn OAI.NumberTheory.Transcendence.Batcher.Layer.j OAI.NumberTheory.Transcendence.Batcher.Layer.mk OAI.NumberTheory.Transcendence.Batcher.Layer.mk.noConfusion OAI.NumberTheory.Transcendence.Batcher.Layer.noConfusion OAI.NumberTheory.Transcendence.Batcher.Layer.rec OAI.NumberTheory.Transcendence.Batcher.Layer.recOn
D 615-616 OAI.NumberTheory.Transcendence.Batcher.xorBit
D 618-619 OAI.NumberTheory.Transcendence.Batcher.Layer.minSel
D 621-625 OAI.NumberTheory.Transcendence.Batcher.advance
D 627-627 OAI.NumberTheory.Transcendence.Batcher.firstBlock
D 629-633 OAI.NumberTheory.Transcendence.Batcher.advance_firstBlock
D 635-637 OAI.NumberTheory.Transcendence.Batcher.strides
D 639-641 OAI.NumberTheory.Transcendence.Batcher.length_strides
D 643-650 OAI.NumberTheory.Transcendence.Batcher.strides_fold
D 652-654 OAI.NumberTheory.Transcendence.Batcher.phases
D 656-664 OAI.NumberTheory.Transcendence.Batcher.length_phases
D 666-672 OAI.NumberTheory.Transcendence.Batcher.phases_fold
D 674-674 OAI.NumberTheory.Transcendence.Batcher.layers
D 676-676 OAI.NumberTheory.Transcendence.Batcher.length_layers
D 678-685 OAI.NumberTheory.Transcendence.Batcher.layers_fold
D 687-688 OAI.NumberTheory.Transcendence.Batcher.logbook
D 690-690 OAI.NumberTheory.Transcendence.Batcher.logbook_first
D 692-693 OAI.NumberTheory.Transcendence.Batcher.logbook_last
D 695-699 OAI.NumberTheory.Transcendence.Batcher.logbook_succ
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/Compound.lean`

```text
D 18-33 OAI.NumberTheory.Transcendence.CauchyBinet.coeff_det_one_add_X_smul_card
D 35-39 OAI.NumberTheory.Transcendence.CauchyBinet.det_one_add_X_mul_comm
D 41-46 OAI.NumberTheory.Transcendence.CauchyBinet.det_mul_eq_sum_principal_minors
D 60-62 OAI.NumberTheory.Transcendence.enumSubEquiv
D 64-66 OAI.NumberTheory.Transcendence.enumSub
D 100-113 Matrix.cauchyBinet
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/FieldDerivation.lean`

```text
D 40-53 OAI.NumberTheory.Transcendence.FieldDerivation.prolong
D 55-63 OAI.NumberTheory.Transcendence.FieldDerivation.extract
D 77-81 OAI.NumberTheory.Transcendence.FieldDerivation.smooth
D 83-94 OAI.NumberTheory.Transcendence.FieldDerivation.section_of_smooth
D 97-134 OAI.NumberTheory.Transcendence.FieldDerivation.lift_independent
D 142-151 OAI.NumberTheory.Transcendence.FieldDerivation.extend_derivation
D 153-158 OAI.NumberTheory.Transcendence.FieldDerivation.derivation_of_independent
D 164-170 OAI.NumberTheory.Transcendence.FieldDerivation.deriv_zero_of_isAlgebraic
D 185-192 OAI.NumberTheory.Transcendence.FieldDerivation.deriv_zero_adjoin
D 194-205 OAI.NumberTheory.Transcendence.FieldDerivation.deriv_zero_of_isAlgebraic_adjoin
D 214-229 OAI.NumberTheory.Transcendence.FieldDerivation.algebraicIndependent_iff_deriv
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/GaussianAbsolute.lean`

```text
D 22-43 OAI.NumberTheory.Transcendence.normalized_integral_abs_gaussianReal
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/KroneckerRank.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/Shared/Matrix/BlockUnitriangular.lean`

```text
D 26-28 Matrix.BlockStrictTriangular
D 30-33 Matrix.BlockUnitriangular
D 39-41 Matrix.blockDepth
D 43-46 Matrix.blockDepth_lt_card
D 48-53 Matrix.blockDepth_lt
D 68-69 Matrix.BlockStrictTriangular.lt
D 194-196 Matrix.blockUnitriangular_iff
D 200-201 Matrix.BlockUnitriangular.sub_one
D 206-207 Matrix.BlockUnitriangular.diag
D 209-210 Matrix.BlockUnitriangular.eq_zero
D 212-213 Matrix.BlockUnitriangular.lt
D 220-226 Matrix.BlockUnitriangular.mk
D 228-229 Matrix.BlockUnitriangular.blockTriangular
D 231-233 Matrix.BlockUnitriangular.mono
D 239-242 Matrix.BlockUnitriangular.submatrix
D 327-337 Matrix.BlockUnitriangular.det
D 340-340 Matrix.BlockUnitriangular.mul_inv
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/Matrix/UnitriangularGrowth.lean`

```text
D 19-57 Matrix.entry_norm_prod_le
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/MvPolynomial/Coefficient.lean`

```text
D 12-14 MvPolynomial.coeff
D 16-18 MvPolynomial.coeff_add_apply
D 20-21 MvPolynomial.coeff_zero_apply
D 24-26 MvPolynomial.coeff_X_apply
D 28-31 MvPolynomial.coeff_monomial_apply
D 33-35 MvPolynomial.coeff_mul_apply
D 42-44 MvPolynomial.coeff_neg_apply
D 46-48 MvPolynomial.coeff_sub_apply
D 54-56 MvPolynomial.coeff_map_apply
D 58-60 MvPolynomial.coeff_sum_apply
D 62-64 MvPolynomial.coeff_C_apply
D 66-68 MvPolynomial.coeff_C_mul_apply
D 70-73 MvPolynomial.coeff_X_mul_apply
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/MvPolynomial/CoeffsSubring.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/Shared/MvPolynomial/Hasse.lean`

```text
D 34-46 Finsupp.induction_add_single_one
D 48-50 Finsupp.choose
D 54-56 Finsupp.choose_of_support_subset
D 61-61 Finsupp.choose_zero_right
D 62-62 Finsupp.choose_self
D 70-75 Finsupp.choose_ne_zero_iff
D 77-78 Finsupp.choose_eq_zero_iff
D 103-122 Finsupp.choose_add_single
D 131-134 MvPolynomial.hasseSeries
D 136-137 MvPolynomial.hasseSeries_C
D 139-140 MvPolynomial.hasseSeries_X
D 142-144 MvPolynomial.hasse
D 146-146 MvPolynomial.coeff_hasseSeries
D 148-149 MvPolynomial.mem_support_hasseSeries
D 157-159 MvPolynomial.hasse_C
D 161-166 MvPolynomial.hasse_X_mul
D 168-171 MvPolynomial.hasse_mul_X
D 173-191 MvPolynomial.hasse_monomial
D 193-194 MvPolynomial.hasse_monomial_eq_zero
D 196-211 MvPolynomial.coeff_hasse
D 213-214 MvPolynomial.constantCoeff_hasse
D 216-216 MvPolynomial.hasse_zero_apply
D 218-219 MvPolynomial.hasse_zero
D 246-251 MvPolynomial.mem_support_of_mem_support_hasse
D 257-261 MvPolynomial.degree_le_of_hasse_ne_zero
D 269-274 MvPolynomial.totalDegree_hasse_le
D 281-287 MvPolynomial.support_subset_support_hasseSeries
D 289-292 MvPolynomial.totalDegree_hasseSeries
D 298-302 MvPolynomial.eval₂Hom_hasseSeries
D 304-310 MvPolynomial.eval₂Hom_add_vars
D 336-338 MvPolynomial.translate
D 342-343 MvPolynomial.translate_X
D 345-345 MvPolynomial.translate_C
D 347-348 MvPolynomial.translate_zero
D 350-351 MvPolynomial.translate_add
D 353-354 MvPolynomial.translate_translate
D 365-367 MvPolynomial.map_translate
D 369-373 MvPolynomial.translate_eq_map_eval
D 375-376 MvPolynomial.coeff_translate
D 378-381 MvPolynomial.constantCoeff_translate
D 401-407 MvPolynomial.support_translate_subset
D 409-410 MvPolynomial.totalDegree_translate_le
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/MvPolynomial/Norm.lean`

```text
D 33-34 MvPolynomial.radiusWeight
D 40-42 MvPolynomial.radiusWeight_nonneg
D 44-46 MvPolynomial.radiusWeight_one
D 48-49 MvPolynomial.radiusWeight_zero
D 51-53 MvPolynomial.radiusWeight_add
D 55-58 MvPolynomial.radiusWeight_single
D 60-62 MvPolynomial.radiusWeight_const
D 66-71 MvPolynomial.map_sum_le_sum
D 81-97 MvPolynomial.L1Aux.addNorm
D 99-105 MvPolynomial.L1Aux.monomial_eq
D 107-117 MvPolynomial.L1Aux.mul_le
D 121-124 MvPolynomial.l1
D 126-127 MvPolynomial.l1_apply
D 136-137 MvPolynomial.l1_apply_one
D 139-145 MvPolynomial.coeff_weight_le_l1
D 147-149 MvPolynomial.coeff_le_l1
D 151-154 MvPolynomial.l1_monomial
D 179-181 OAI.NumberTheory.Transcendence.MvPolynomialNorm.instSeminormedCommRingMvPolynomial_oAI
D 191-192 MvPolynomial.norm_eq_l1
D 194-195 MvPolynomial.norm_eq_sum
D 202-203 MvPolynomial.norm_coeff_le
D 205-208 MvPolynomial.norm_monomial
D 210-212 MvPolynomial.norm_C
D 214-216 MvPolynomial.norm_X
D 226-233 OAI.NumberTheory.Transcendence.MvPolynomialNorm.instNormedCommRingMvPolynomial_oAI
D 266-287 MvPolynomial.eval₂Hom_le_l1
D 299-303 MvPolynomial.l1_le_of_radiusWeight_le
D 305-309 MvPolynomial.l1_const_le
D 387-394 MvPolynomial.norm_eval₂Hom_le_pow
D 409-412 MvPolynomial.norm_bind₁_le_pow
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/MvPolynomial/Sum.lean`

```text
D 47-49 MvPolynomial.coeff_coeff_sumAlgEquiv
D 55-58 MvPolynomial.coeff_coeff_commAlgEquiv
D 84-91 MvPolynomial.eval₂Hom_sumAlgEquiv
D 98-102 MvPolynomial.mem_support_coeff_sumAlgEquiv
D 174-180 MvPolynomial.commAlgEquiv_sumAlgEquiv
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/MvPolynomial/Support.lean`

```text
D 22-24 MvPolynomial.eq_of_mem_support_monomial
D 26-28 MvPolynomial.eq_zero_of_mem_support_C
D 39-42 MvPolynomial.mem_support_sum
D 44-48 MvPolynomial.mem_support_mul
D 75-88 Finsupp.induction_single_one
D 90-113 MvPolynomial.mem_support_eval₂Hom_rel
D 115-125 MvPolynomial.mem_support_bind₁_rel
D 150-152 MvPolynomial.totalDegree_le_iff
D 154-156 MvPolynomial.degree_le_totalDegree
D 158-165 MvPolynomial.totalDegree_bind₁_le
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/PolyAction/Coords.lean`

```text
D 27-28 OAI.NumberTheory.Transcendence.PolyAction.degree_opt
D 30-43 OAI.NumberTheory.Transcendence.PolyAction.Mon.homogEquiv
D 49-54 OAI.NumberTheory.Transcendence.PolyAction.Mon.card
D 62-65 OAI.NumberTheory.Transcendence.PolyAction.map_evalVec
D 85-89 OAI.NumberTheory.Transcendence.PolyAction.coeffVec
E 91-92 OAI.NumberTheory.Transcendence.PolyAction.coeffVec_apply
D 94-102 OAI.NumberTheory.Transcendence.PolyAction.coeffVec_ext
D 111-115 OAI.NumberTheory.Transcendence.PolyAction.fromCoeffs
D 117-119 OAI.NumberTheory.Transcendence.PolyAction.fromCoeffs_apply
D 121-123 OAI.NumberTheory.Transcendence.PolyAction.totalDegree_fromCoeffs
D 125-128 OAI.NumberTheory.Transcendence.PolyAction.coeffVec_fromCoeffs
D 130-132 OAI.NumberTheory.Transcendence.PolyAction.fromCoeffs_coeffVec
D 138-140 OAI.NumberTheory.Transcendence.PolyAction.eval₂Hom_fromCoeffs
D 142-144 OAI.NumberTheory.Transcendence.PolyAction.eval_fromCoeffs
D 150-152 OAI.NumberTheory.Transcendence.PolyAction.coeffVec_dotProduct
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/PolyAction/Defs.lean`

```text
D 27-31 OAI.NumberTheory.Transcendence.PolyAction.Mon OAI.NumberTheory.Transcendence.PolyAction.Mon.casesOn OAI.NumberTheory.Transcendence.PolyAction.Mon.ext OAI.NumberTheory.Transcendence.PolyAction.Mon.ext_iff OAI.NumberTheory.Transcendence.PolyAction.Mon.le OAI.NumberTheory.Transcendence.PolyAction.Mon.mk OAI.NumberTheory.Transcendence.PolyAction.Mon.mk.noConfusion OAI.NumberTheory.Transcendence.PolyAction.Mon.noConfusion OAI.NumberTheory.Transcendence.PolyAction.Mon.rec OAI.NumberTheory.Transcendence.PolyAction.Mon.recOn OAI.NumberTheory.Transcendence.PolyAction.Mon.val
D 37-37 OAI.NumberTheory.Transcendence.PolyAction.Mon.instZero
D 41-41 OAI.NumberTheory.Transcendence.PolyAction.Mon.val_injective
D 43-45 OAI.NumberTheory.Transcendence.PolyAction.Mon.equivSubtype
D 47-49 OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite
D 51-52 OAI.NumberTheory.Transcendence.PolyAction.Mon.instDecidableEq
D 54-54 OAI.NumberTheory.Transcendence.PolyAction.Mon.instInhabited
D 56-57 OAI.NumberTheory.Transcendence.PolyAction.Mon.apply_le
D 59-66 OAI.NumberTheory.Transcendence.PolyAction.Mon.card_le
D 70-72 OAI.NumberTheory.Transcendence.PolyAction.evalVec
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/PowerSpan.lean`

```text
D 25-45 OAI.NumberTheory.Transcendence.zcl_submodule
D 53-69 OAI.NumberTheory.Transcendence.Tensor.tpow_mem_span_of_zcl
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/Rank.lean`

```text
D 27-58 Matrix.det_submatrix_ne_zero_iff
D 60-70 Matrix.exists_independent_rows
D 72-74 Matrix.exists_independent_cols
D 76-84 Matrix.exists_submatrix_det_ne_zero
D 87-91 Matrix.le_rank_of_submatrix_det_ne_zero
D 93-102 Matrix.le_rank_iff_minor
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Energy.lean`

```text
D 31-32 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.fermionEnergy
D 37-40 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.weight_eq_twice_energy
D 42-43 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.fermionStates
D 45-49 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.mem_fermionStates
D 51-52 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.states_eq_fermionStates
D 54-55 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.fermionCount
D 57-58 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.fermionCount_pos
D 60-62 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.fermionLogPartition
D 64-66 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.summable_modeWeight
D 68-72 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.summable_fermionWeight
D 74-81 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.tsum_fermionWeight
D 83-97 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.fermionCount_le_exp
D 115-123 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.exists_tilt_near_one
D 125-171 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.tendsto_log_fermionCount_div_sqrt_of_partition
D 173-177 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.tendsto_logb_fermionCount_div_sqrt_of_log
D 195-196 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.fermionProfile
D 198-199 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.fermionFreeEnergy
D 201-202 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.fermionProfile_pos
D 204-206 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.antitone_fermionProfile
D 208-211 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.summable_profile_nat
D 213-216 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.integrable_profile_scaled
D 218-226 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.fermionFreeEnergy_pos
D 228-262 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.fermionLogPartition_integral_bounds
D 264-273 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.tendsto_fermionFreeEnergy
D 293-303 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.eventually_exp_le_exp_div_of_rate
D 305-315 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.eventually_fermion_tilt
D 317-348 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.eventually_fermion_tilt_tails
D 363-402 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.fermionPartition_le_window
D 418-426 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.tendsto_fermionLogPartition_scaled
D 428-452 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.eventually_fermionCount_sqrt_lower
D 454-458 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.tendsto_log_fermionCount_div_sqrt
D 460-464 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.tendsto_logb_fermionCount_div_sqrt
D 482-511 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.tendsto_label_log_of_states
D 513-539 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.tendsto_logb_cube_overhead
D 561-561 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.countCoefficient
D 563-564 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.countCoefficient_pos
D 566-568 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.tendsto_natCast_sq
D 570-581 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.tendsto_floor_scaled
D 583-608 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.tendsto_states_log
D 610-611 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.scaledCutoff
D 613-614 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.scaledShift
D 616-618 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.scaledCutoff_le
D 620-630 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.tendsto_scaledCutoff
D 632-635 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.tendsto_scaledShift
D 637-657 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.tendsto_shifted_cutoffs
D 659-664 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.eventually_dim_pos
D 666-673 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.tendsto_logb_product
D 675-704 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.exists_scaled_dimensions
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Extraction.lean`

```text
D 25-29 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.sum_fock_modes
D 31-56 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.normal_matrix_apply
D 58-60 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.fieldWord
D 62-65 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.fieldMatrix
D 67-74 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.fieldMatrix_apply
D 94-114 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.supercommutator_apply_eq_sum
D 116-128 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.fieldMatrix_commutator_apply
D 151-153 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.fullContractions
D 155-162 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.fullContractions_cons
D 164-178 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.eraseIdx_ofFn
D 180-192 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.fullContractions_step
D 194-212 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.fullContractions_eq_det
D 214-219 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.sorted_ofFn
D 221-236 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.fullContractions_kernelNumerator
D 248-264 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.fullContractions_map
D 266-274 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.fullContractions_tagged_kernelNumerator
D 289-295 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.wordWeight_fieldWord
D 297-316 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.eventually_cleared_wick_sum
D 330-339 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.LaurentCrossingIdentity
D 358-377 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.laurentCrossingIdentity
D 392-420 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.coeff_pair
D 422-441 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.coeff_field_pair
D 458-462 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.coeff_sign_mul
D 464-497 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.coeff_supercomm
D 499-501 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.eventually_fits
D 503-516 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.truncatedIdentity_of_laurent
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean`

```text
D 27-27 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.State
D 29-30 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.weight
D 32-35 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.mode_lt_weight
D 37-40 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.card_le_weight
D 42-44 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.states
D 46-50 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.mem_states
D 52-52 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Label
D 54-55 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.empty_mem_states_nat
D 57-58 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.label_nonempty
D 60-62 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.label_weight_le
D 64-65 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.card_label
D 88-88 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.ModeMatrix
D 90-90 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.order
D 92-92 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.multiplier
D 94-94 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.PlusStates
D 95-95 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.MinusStates
D 97-108 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.CoefficientIdentity
D 110-115 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Factors OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Factors.casesOn OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Factors.minusLeft OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Factors.minusRight OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Factors.mk OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Factors.mk.noConfusion OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Factors.noConfusion OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Factors.plusLeft OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Factors.plusRight OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Factors.rec OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Factors.recOn
D 117-120 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Factors.entry
D 122-122 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.BlockTag
D 124-126 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.tag
D 128-128 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Channel
D 130-133 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.card_channel
D 135-150 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.split
D 152-170 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.split_entry
D 172-179 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Factors.rowMap
D 181-185 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Factors.rowMap_entry
D 187-203 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.exists_integral_factors
D 219-224 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.stateMinor
D 226-227 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.pascalMinor
D 229-231 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.pairingSign
D 233-235 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.pairing
D 237-249 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.pascal_gram_entry
D 265-278 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.principal
D 280-285 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.stateMinor_of_card
D 287-292 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.sum_powersetCard_fin_val
D 294-301 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.orderEmb_map_val
D 303-358 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.pascal_gram_minor
D 372-381 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.pascalMinor_self
D 383-389 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.weight_enumeration
D 391-421 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.eq_or_weight_lt_of_pascalMinor_ne_zero
D 440-441 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.pascalMatrix
D 443-466 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.det_pascalMatrix
D 468-500 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.gram_pairing
D 502-513 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.pairing_left_inverse
D 533-534 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.wedgeSign
D 536-537 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.negativeChoose
D 539-547 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.listMode
D 549-550 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.blockMode
D 552-554 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.weight_erase_add
D 556-556 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.listWeight
D 558-578 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.weight_eq_of_listMode_ne_zero
D 580-583 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.listWeight_sort
D 585-587 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.weight_eq_of_blockMode_ne_zero
D 609-619 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.TruncatedIdentity
D 621-627 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.states_subset
D 629-683 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.coefficientIdentity_of_truncated
D 704-705 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.FieldLabel
D 707-708 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.fieldExponent
D 710-711 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.creationCoeff
D 713-714 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.annihilationCoeff
D 716-722 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.mixedNormal
D 724-726 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.modeDegree
D 728-732 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.modeDegree_of_listMode_ne_zero
D 749-751 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.weight_erase_cast
D 753-759 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.modeDegree_create
D 761-767 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.modeDegree_annihilate
D 769-772 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.combine_modes
D 774-800 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.mixedNormal_one_variable
D 817-823 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.truncatedRhs
D 825-832 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.two_mul_order_add
D 834-856 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.truncatedRhs_eq_zero_of_weight_ne
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Kernel.lean`

```text
D 33-34 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.kernelNumerator
D 36-39 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.forwardKernel
D 41-42 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.reverseKernel
D 44-46 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.forwardKernel_succ_nat
D 48-66 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.differentiated_kernel
D 68-69 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.kernelDifference
D 71-73 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.annihilate
D 75-93 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.difference_forwardKernel
D 95-103 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.difference_reverseKernel
D 105-112 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.iterate_forwardKernel
D 114-121 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.iterate_reverseKernel
D 123-132 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.kernel_zero_equal
D 134-142 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.kernel_partial_cancellation
D 144-154 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.kernel_full_delta
D 177-179 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.poleEmbed
D 181-186 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.poleEmbed_mul
D 188-192 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.PoleApprox
D 196-202 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.PoleApprox.constant
D 204-219 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.PoleApprox.mul
D 223-228 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.trimPole
D 230-231 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.approxPoly
D 233-242 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.trimPole_eq_embed
D 244-249 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.PoleApprox.trim
D 251-254 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.coeff_toLaurent_nat
D 256-262 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.coeff_toLaurent_neg
D 264-282 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.PoleApprox.coeff
D 304-321 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.contractionPolynomial_forward
D 339-344 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.reverse_kernelNumerator
D 346-357 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.reverse_contraction_mode
D 359-379 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.neg_contractionPolynomial_reverse
D 395-405 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.poleApprox_contractionPolynomial
D 424-425 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.wordWeight
D 427-433 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.wordWeight_eq
D 435-446 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.wordWeight_erase
D 450-454 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.poleOrder
D 456-469 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.twice_poleOrder_add_residual
D 471-479 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.poleOrder_le_of_residual_ne_nil
D 481-490 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.poleOrder_eq_of_residual_nil
D 512-533 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.weight_product_estimate
D 553-567 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.weightPoleApprox
D 586-588 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.laurentAction
D 590-593 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.laurentAction_coeff
D 595-604 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.eventually_coeff_mul_residual
D 606-615 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.coeff_clear_pow
D 617-624 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.eventually_kernelDifference_iterate
D 626-636 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.eventually_coeff_clear_residual
D 638-643 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.laurentAction_kernel_partial_cancellation
D 645-653 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.laurentAction_kernel_full_delta
D 655-662 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.iterate_kernelDifference_const_mul
D 664-666 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.laurentAction_const_mul
D 668-675 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.eventually_coeff_clear_residual_const_mul
D 677-688 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.eventually_coeff_clear_partial
D 690-700 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.eventually_coeff_clear_full
D 721-728 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.sum_empty_residual
D 730-750 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.eventually_clear_of_coeff
D 767-783 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.eventually_clear_term
D 803-806 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.multiplier_succ_succ
D 808-826 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.iterate_kernelDifference_eq_sum
D 840-843 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.coeff_clear_pow_multiplier
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Rigidity.lean`

```text
D 41-47 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.ShiftedCrossingCost
D 49-55 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.exists_positive_direction
D 57-76 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.eventually_cost_lt
D 78-122 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.ShiftedCrossingCost.smooth_dual
D 143-146 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.smoothNormDerivatives
D 148-152 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.smoothNormDerivatives_norm_le_one
D 154-175 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.exists_smoothNormDerivative_gt
D 190-208 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.mem_closure_convexHull_of_norming
D 226-244 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.crossingBound_closure_convexHull
D 248-257 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.closure_convexHull_smoothNormDerivatives
D 259-271 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.dualBall_crossingBound_of_smooth
D 281-290 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.parallelogram_eq_of_le
D 292-306 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.innerProductSpace_of_dualParallelogramLe
D 308-325 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.innerProductSpace_of_dualBallParallelogramLe
D 331-342 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.ShiftedCrossingCost.innerProductSpace
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Sector.lean`

```text
D 28-32 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.IsSegment
D 34-35 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.IsGeodesic
D 45-47 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.SectorFraction
D 49-53 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.SectorBusemann
D 55-56 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.sectorSegment
D 58-67 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.sectorSegment_fraction
D 69-72 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.SectorBusemann.fraction_unique
D 74-76 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.sectorDomain
D 78-82 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.sectorRatio_mem
D 84-86 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.sectorMap
D 88-108 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.sectorMap_boundary_dist
D 110-122 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.radial_fraction
D 124-167 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.sectorMap_affine
D 169-177 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.sectorMap_axes
D 203-235 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.convex_chord_dist_le
D 237-244 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.convex_chord_dist_eq
D 262-295 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.convex_chord_dist_boundary
D 313-361 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.seminorm_of_interior_chords
D 363-375 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.convex_seminorm_of_affine
D 385-392 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.convex_sectorDomain
D 394-405 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.sectorDomain_Icc_interior_nonempty
D 409-428 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.sectorMap_triangle_seminorm
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Wick.lean`

```text
D 31-35 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.normal
D 37-38 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.contractions
D 40-63 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.contractions_cons
D 65-82 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.ann_mul_normal
D 103-106 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching
D 108-113 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.matchingFintype
D 117-121 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.residual
D 123-130 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.weight
D 132-147 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.residual_sign
D 153-155 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.wickSum
D 157-164 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.wickSum_cons
D 168-177 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.wickSum_normal_cons
D 179-197 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.normal_mul_normal
D 218-226 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.normal_prefix_smul
D 229-239 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.normal_swap_adjacent
D 242-250 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.normal_move_one
D 253-264 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.normal_swap_blocks
D 267-270 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.normal_append_swap
D 284-288 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.skipCol
D 290-298 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.pairAt
D 300-303 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.noCols
D 305-309 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.reverse
D 323-327 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.leftRest
D 329-333 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.rightRest
D 335-340 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.residual_eq_append
D 342-347 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.rest_skipCol
D 349-359 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.rest_pairAt
D 361-365 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.rest_noCols
D 367-376 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.rest_reverse
D 378-380 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.leftRest_reverse
D 382-384 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.rightRest_reverse
D 398-402 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.edges
D 404-416 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.edges_le
D 418-423 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.edges_skipCol
D 425-433 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.edges_pairAt
D 435-436 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.edges_noCols
D 438-442 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.edges_reverse
D 444-452 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.weight_skipCol
D 454-470 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.weight_pairAt
D 472-473 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.weight_noCols
D 475-482 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.sign_skip
D 484-491 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.sign_pair
D 493-520 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.weight_reverse
D 534-547 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.length_rest_add_edges
D 549-552 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.leftRest_length
D 554-557 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.rightRest_length
D 571-578 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.reverse_skipCol
D 580-595 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.reverse_pairAt
D 597-603 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.reverse_reverse
D 605-610 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Matching.reverseEquiv
D 628-638 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.wickTerm_reverse
D 641-650 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.wickSum_reverse
D 671-678 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.weighted_anticommutator
D 680-685 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.weighted_same_modes
D 687-693 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.weighted_mixed_modes
D 711-715 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.wedgeSign_insert
D 717-722 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.wedgeSign_erase
D 724-725 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.wedgeSign_mul_self
D 744-744 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.FockState
D 746-747 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.FockState.erase
D 749-751 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.FockState.insert
D 755-757 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.creation
D 759-760 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.annihilation
D 762-764 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.creation_apply
D 766-792 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.annihilation_apply
D 794-799 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.creation_mul_apply
D 801-807 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.mul_annihilation_apply
D 809-814 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.annihilation_mul_apply
D 816-835 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.creation_mul_creation
D 837-841 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.annihilation_mul_annihilation
D 843-875 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.annihilation_mul_creation
D 887-890 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.contractionPolynomial
D 903-906 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.creationField
D 908-911 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.annihilationField
D 928-930 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.creationField_anticommute
D 932-934 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.annihilationField_anticommute
D 936-939 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.annihilationField_creationField
D 941-947 OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.finite_normal_mul_normal
```

### `vendor/OAI/NumberTheory/Transcendence/Shared/ZariskiCurve.lean`

```text
D 30-33 OAI.NumberTheory.Transcendence.zcl
D 35-36 OAI.NumberTheory.Transcendence.subset_zcl
D 43-56 OAI.NumberTheory.Transcendence.mapsTo_zcl_of_polynomial
D 67-85 OAI.NumberTheory.Transcendence.polynomialCurve_zero_mem_zcl
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Bound.lean`

```text
E 27-32 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Hint OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Hint.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Hint.le OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Hint.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Hint.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Hint.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Hint.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Hint.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Hint.up OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Hint.x OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Hint.y
E 34-40 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Cert OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Cert.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Cert.gr OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Cert.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Cert.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Cert.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Cert.pr OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Cert.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Cert.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Cert.x OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.instInhabitedCert
E 42-42 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.app
E 44-44 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lit
E 46-47 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.truth
E 49-49 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.ge
E 51-53 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.ve
E 55-56 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.sameDeg
E 58-63 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lexLE
E 65-67 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.fmtN
E 69-70 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.fmt
E 72-85 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.cmp
E 87-90 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Mode OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Mode.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Mode.log OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Mode.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Mode.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Mode.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Mode.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Mode.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Mode.s OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Mode.up
E 92-92 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.Mode.v
E 94-97 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.changeGrade
E 99-100 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.trans
E 102-105 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.unitCoef
E 107-108 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.trim
E 110-116 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.align
E 118-119 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.ofEq
E 121-122 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.litDirect
E 124-134 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.litCert
E 136-140 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.addGrades
E 142-154 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.B OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.B.elim OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.B.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.N OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.N.elim OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.N.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.T OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.T.elim OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.T.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.add OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.add.elim OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.add.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.ctorElim OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.div OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.div.elim OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.div.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.lit OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.lit.elim OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.lit.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.max OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.max.elim OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.max.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.mul OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.mul.elim OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.mul.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.other OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.other.elim OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.pow OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.pow.elim OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.pow.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.step OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.step.elim OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.step.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.sub OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.sub.elim OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.View.sub.noConfusion
E 156-166 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.step?
E 168-189 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.view
E 191-214 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.num?
E 216-219 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.num
E 221-223 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.topPair
E 225-233 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.logAdd
E 235-235 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.M
E 237-245 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.either
E 247-247 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.clean
E 249-260 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.fromScale
E 262-263 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.checkScale
E 267-277 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.derive
E 279-339 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.deriveCore
E 343-354 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.ineq
E 356-368 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.proveIneq
E 370-394 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.diagBound
E 396-419 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Bound___elabRules_OAI_NumberTheory_Transcendence_Tensor_Diagonal_BoundCore_diagBound_1
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/BoundCore.lean`

```text
D 13-18 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.b OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.c OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.n OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.t OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.instBEqG OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.instBEqG.beq OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.instInhabitedG OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.instReprG OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.instReprG.repr
D 20-29 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.dom
D 35-38 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.evalBundle
D 40-40 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v
D 42-43 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_eq
D 45-52 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.jump
D 54-56 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.jumpB
D 58-62 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.auxT
D 64-68 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.auxN
D 70-90 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom
D 92-92 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit
D 93-93 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_T
D 94-94 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B
D 95-95 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_N
D 97-98 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mul
D 100-102 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_mul
D 104-105 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.pow
D 107-108 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_pow
D 110-111 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.coef
D 113-115 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_add
D 117-118 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R
D 120-123 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq
D 125-128 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans
D 130-134 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul
D 136-139 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_pow
D 141-145 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add
D 147-147 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_zero
D 149-150 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_two
D 152-156 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_mul
D 158-165 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow
D 167-170 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_add
D 172-174 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_N
D 176-177 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_B
E 179-181 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_T
E 183-185 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_T_lo
D 187-190 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_lo
D 192-195 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi
E 197-199 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi'
D 201-202 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.le_of_zeros
D 204-204 OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Clip.lean`

```text
D 37-43 OAI.NumberTheory.Transcendence.Tensor.Diagonal.prod_two_zpow
D 45-46 OAI.NumberTheory.Transcendence.Tensor.Diagonal.err_eq_zpow
D 49-55 OAI.NumberTheory.Transcendence.Tensor.Diagonal.abs_prod_le_two_zpow
D 58-68 OAI.NumberTheory.Transcendence.Tensor.Diagonal.abs_sum_le_two_zpow
D 70-76 OAI.NumberTheory.Transcendence.Tensor.Diagonal.abs_mul_le_two
D 78-84 OAI.NumberTheory.Transcendence.Tensor.Diagonal.abs_sub_le_two
D 86-87 OAI.NumberTheory.Transcendence.Tensor.Diagonal.abs_two_zpow_le
D 89-125 OAI.NumberTheory.Transcendence.Tensor.Diagonal.abs_sum_product_tail
D 127-130 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Clip
D 132-133 OAI.NumberTheory.Transcendence.Tensor.Diagonal.instDecidableClip
D 135-142 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Clip.lower
D 145-161 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Clip.high_bound
D 164-171 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Near.omit_pos
D 174-183 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Near.omit_pos_sum
D 186-225 OAI.NumberTheory.Transcendence.Tensor.Diagonal.factor_bounds
D 227-290 OAI.NumberTheory.Transcendence.Tensor.Diagonal.clip_prod
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSL.lean`

```text
D 40-40 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Signals
D 42-44 OAI.NumberTheory.Transcendence.Tensor.Diagonal.available
D 46-52 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.step OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.stop
D 54-54 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit
D 56-57 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test
D 59-60 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits
D 62-67 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.finite OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.idx OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.inj OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.val
D 71-73 OAI.NumberTheory.Transcendence.Tensor.Diagonal.coords
D 79-79 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len
D 81-82 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.ofFn
D 84-84 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.src
D 86-88 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy
D 90-93 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.len_le OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.test
D 97-100 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.word
D 102-105 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.bool
D 112-115 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.restrict
D 117-118 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.equiv
D 120-121 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.subtype
D 123-129 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.prod
D 131-135 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.pi
D 137-147 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.option
D 149-152 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.sum
D 156-158 OAI.NumberTheory.Transcendence.Tensor.Diagonal.finBit_hi
D 160-169 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.fin
D 171-172 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.tiny
D 174-174 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Signed
D 176-185 OAI.NumberTheory.Transcendence.Tensor.Diagonal.testBit_hi
D 187-209 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.signed
D 211-212 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.finite_dom
D 214-214 OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
D 220-223 OAI.NumberTheory.Transcendence.Tensor.Diagonal.available_sup
D 225-228 OAI.NumberTheory.Transcendence.Tensor.Diagonal.available_insert
D 232-246 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.weaken
D 248-249 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.mono
D 251-252 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.widen
D 254-255 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.more
D 257-258 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.sub
D 260-262 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.keep
D 264-264 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.refl
D 266-272 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.trans
D 274-276 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.union
D 278-279 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.bit
D 292-293 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.mono
D 295-296 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.widen
D 298-299 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.more
D 301-302 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.const
D 304-306 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.congr
D 308-309 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.after
D 311-312 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.input
D 314-315 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.coord
D 317-318 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.src
D 325-326 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.mono
D 328-329 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.widen
D 334-334 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.const
D 336-337 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.congr
D 339-340 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.after
D 342-344 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.bit
D 348-349 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.test
D 351-353 OAI.NumberTheory.Transcendence.Tensor.Diagonal.test_bit_iff
D 358-359 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.mono
D 361-362 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.widen
D 367-367 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.const
D 369-370 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.congr
D 372-373 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.after
D 380-381 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.mono
D 383-384 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.widen
D 386-387 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.more
D 389-389 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.const
D 391-392 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.congr
D 394-395 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.after
D 399-399 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.id
D 404-405 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.mono
D 407-408 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.widen
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLArithmetic.lean`

```text
D 30-31 OAI.NumberTheory.Transcendence.Tensor.Diagonal.lowBits
D 33-35 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low
D 41-42 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.mono
D 47-49 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.after
D 51-52 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.congr
D 54-55 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.empty
D 57-58 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.input
D 60-61 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.const
D 63-64 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.cut
D 66-68 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.bit
D 70-72 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.of_bit
D 74-79 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.cons
D 81-84 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.bodd
D 86-91 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.div2
D 93-102 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.mask
D 104-104 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.carry
D 105-105 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.parity
D 107-114 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.ripple
D 116-131 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.add_carry
D 133-135 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.add
D 137-142 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.lnot
D 144-147 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.sub
D 149-152 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.partial_mul
D 154-166 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.mul
D 168-175 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.sum
D 177-184 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Low.prod
D 194-195 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.low
D 197-204 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.of_small
D 206-208 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.of_low
D 210-214 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.add
D 216-220 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.sub
D 222-226 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.mul
D 228-230 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.neg
D 232-234 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.sign_test
D 236-241 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.lt
D 243-247 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.le
D 249-253 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.sum
D 255-259 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.prod
D 261-272 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.prod_sign
D 278-280 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_signed
D 282-285 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.easy_signed_iff
D 287-288 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.signed_val
D 292-294 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.signed
D 296-299 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.eq
D 303-305 OAI.NumberTheory.Transcendence.Tensor.Diagonal.NDigits
D 311-311 OAI.NumberTheory.Transcendence.Tensor.Diagonal.NDigits.cast
D 313-313 OAI.NumberTheory.Transcendence.Tensor.Diagonal.NDigits.testBit
D 315-315 OAI.NumberTheory.Transcendence.Tensor.Diagonal.NDigits.mono
D 323-323 OAI.NumberTheory.Transcendence.Tensor.Diagonal.NDigits.const
D 361-368 OAI.NumberTheory.Transcendence.Tensor.Diagonal.NDigits.add
D 370-377 OAI.NumberTheory.Transcendence.Tensor.Diagonal.NDigits.mul
D 397-400 OAI.NumberTheory.Transcendence.Tensor.Diagonal.NDigits.lt
D 402-405 OAI.NumberTheory.Transcendence.Tensor.Diagonal.NDigits.le
D 407-410 OAI.NumberTheory.Transcendence.Tensor.Diagonal.NDigits.eq
D 445-447 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_fin
D 449-450 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_tiny
D 452-457 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.easy_fin_iff
D 459-460 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.fin_val
D 467-469 OAI.NumberTheory.Transcendence.Tensor.Diagonal.testBit_ofBits_fin
D 471-479 OAI.NumberTheory.Transcendence.Tensor.Diagonal.NDigits.ofBits_iff
D 483-486 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.ofBits_fin_val
D 488-491 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.range_fin
D 493-500 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.fast_fin
D 502-504 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.fast_tiny
D 522-542 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.range_signed
D 544-556 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.fast_signed
D 562-562 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.pos
D 564-573 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.encNat
D 575-576 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.embedFin
D 578-581 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.testBit_encNat
D 594-594 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.order
D 598-605 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.easy_encNat_iff
D 607-608 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.encNat
D 610-613 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.easy_embedFin_iff
D 618-621 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.order_lt
D 623-626 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.order_le
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLGrid.lean`

```text
D 20-20 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.V
D 22-27 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn
D 29-30 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end
D 32-33 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up
D 35-36 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end
D 38-39 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right
D 41-42 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end
D 44-45 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down
D 47-48 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end
D 50-51 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left
D 53-61 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.grid
D 63-63 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip
D 65-77 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.connected
D 85-92 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.cell_glue
D 94-109 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.row_sweep
D 111-121 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.area_prefix
D 123-124 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.start
D 126-168 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.disk
D 172-173 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.terminal
D 175-185 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.terminal_iff
D 187-196 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.panel
D 203-204 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.State
D 206-206 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.name
D 208-209 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.name_lt
D 211-212 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.name_inj
D 214-216 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.label
D 218-221 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.rule
D 223-229 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.slab
D 231-232 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.run
D 234-238 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.run_inj
D 240-241 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.valid
D 243-250 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.valid_run
D 252-280 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.range_of_valid
D 282-288 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.term_run
D 290-294 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.weight_run
D 296-303 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.push_sum
D 305-313 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.value
D 315-340 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.small
D 345-369 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.slab
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLift.lean`

```text
D 32-33 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.from_input
D 35-40 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.decoder
D 42-44 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.injective
D 46-68 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.test_image_exists
D 70-73 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.test_image
D 75-87 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.digits_extend
D 93-95 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.patch
D 97-99 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.patch_apply
D 101-103 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.patch_outside
D 105-106 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.patch_injective
D 108-109 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.intoFin
D 114-120 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.patch
D 122-124 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.of_patch
D 130-136 OAI.NumberTheory.Transcendence.Tensor.Diagonal.JointPairs
D 138-140 OAI.NumberTheory.Transcendence.Tensor.Diagonal.JointPairs.of_mem
D 155-155 OAI.NumberTheory.Transcendence.Tensor.Diagonal.JointPairs.Script
D 157-195 OAI.NumberTheory.Transcendence.Tensor.Diagonal.JointPairs.helpers
D 197-199 OAI.NumberTheory.Transcendence.Tensor.Diagonal.JointPairs.view
D 201-222 OAI.NumberTheory.Transcendence.Tensor.Diagonal.JointPairs.lift
D 230-230 OAI.NumberTheory.Transcendence.Tensor.Diagonal.JointPairs.scriptCodec
D 232-232 OAI.NumberTheory.Transcendence.Tensor.Diagonal.JointPairs.count
D 234-235 OAI.NumberTheory.Transcendence.Tensor.Diagonal.JointPairs.count_eq
D 237-237 OAI.NumberTheory.Transcendence.Tensor.Diagonal.JointPairs.width
D 239-241 OAI.NumberTheory.Transcendence.Tensor.Diagonal.JointPairs.pair
D 243-244 OAI.NumberTheory.Transcendence.Tensor.Diagonal.JointPairs.queryCodec
D 246-248 OAI.NumberTheory.Transcendence.Tensor.Diagonal.JointPairs.len_query
D 252-256 OAI.NumberTheory.Transcendence.Tensor.Diagonal.JointPairs.request
D 258-268 OAI.NumberTheory.Transcendence.Tensor.Diagonal.JointPairs.easy_request
D 270-287 OAI.NumberTheory.Transcendence.Tensor.Diagonal.JointPairs.realize
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean`

```text
D 27-38 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.iUnion
D 40-42 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.range
D 44-46 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.make
D 48-52 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.gateFin
D 56-61 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.gate
D 65-67 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.map
D 69-72 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.map₂
D 74-78 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.map₃
D 80-80 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.not
D 88-90 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.eq
D 97-98 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.map
D 100-102 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.map₂
D 104-104 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.not
D 106-107 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.and
D 109-110 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.or
D 112-113 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.imp
D 115-116 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.iff
D 118-128 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.ball
D 130-140 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.bex
D 142-145 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.all
D 147-150 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.ex
D 156-158 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Signals.pull
D 160-161 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Signals.pull_insert
D 163-167 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Signals.available_pull
D 169-173 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Signals.pull_range
D 175-176 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.pull_src
D 178-189 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.pull
D 191-193 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.pull
D 198-200 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.pull
D 202-204 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.pull
D 209-214 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.comp
D 216-217 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.comp
D 219-221 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.comp
D 223-226 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.comp
D 233-235 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.comp_word
D 237-240 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.comp_word
D 242-245 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.rewire
D 249-268 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.extend
D 270-274 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.extend
D 276-279 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.extend
D 281-282 OAI.NumberTheory.Transcendence.Tensor.Diagonal.coords_pull_val
D 284-286 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.extend_src
D 288-290 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.extend_src
D 294-297 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.ite
D 299-302 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test.ite
D 304-307 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.ite
D 309-312 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.ite
D 314-326 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.by_cases
D 335-340 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.by_cases
D 342-347 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.by_cases
D 395-398 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.eq
D 400-402 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.eq_const
D 404-408 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.gate
D 410-412 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.gate_test
D 414-416 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.gate_digits
D 418-420 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.gate_easy
D 422-427 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.fast_short
D 429-439 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.test_exists
D 441-444 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.check
D 446-449 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.check_input
D 451-451 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_word
D 453-455 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.fast_word
D 457-459 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_bool
D 461-462 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.easy_bool_iff
D 464-467 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.fast_bool
D 486-487 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.easy_restrict_iff
D 489-490 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.easy_equiv_iff
D 495-496 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.val
D 498-504 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.restrict
D 506-512 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.equiv
D 514-517 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.subtype
D 521-524 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_prod
D 526-533 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.easy_prod_iff
D 535-536 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.fst
D 538-539 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.snd
D 541-543 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.prod
D 545-559 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.prod
D 566-569 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_pi
D 573-575 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.easy_pi_iff
D 577-578 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.apply
D 583-600 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.pi
D 606-608 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_option
D 610-613 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.some
D 615-616 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.isSome
D 618-619 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.of_some
D 621-624 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.get
D 626-658 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.option
D 664-666 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.inl
D 668-670 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.inr
D 675-677 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.getLeft?
D 679-681 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.getRight?
D 683-685 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.isLeft
D 691-693 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.getLeft
D 695-697 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.getRight
D 701-710 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.sum
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLRealize.lean`

```text
D 28-29 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.Ref
D 31-32 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.read
D 38-46 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.arg OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.op OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.out OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.trace OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.trace_iff
D 50-51 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.eval
D 53-53 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.fromIn
D 55-56 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.read_fromIn
D 58-64 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.blank
D 66-67 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.extend
D 69-73 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.shift
D 75-77 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.read_shift
D 79-108 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.cons
D 110-116 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.from_available
D 121-151 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.realize_from
D 153-157 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Makes.realize
D 161-180 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.realize
D 207-226 OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.Word OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.bit OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.bit_col OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.col OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.finite OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.inj OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.le OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.ok OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.onto OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.row OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.score OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.score_col OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.small OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.valid
D 232-233 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.Slot
D 234-234 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.Word
D 238-238 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.smallQ
D 239-239 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.bitQ
D 240-240 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.rowQ
D 241-241 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.argQ
D 243-249 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.query
D 251-251 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.rows
D 252-253 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.cols
D 255-258 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.ok
D 260-262 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.valid
D 264-283 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.onto
D 285-286 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.rows_inj
D 288-289 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.score
D 291-295 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.small
D 297-302 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.score_of
D 304-307 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.score_cols
D 309-313 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.bit_cols
D 315-318 OAI.NumberTheory.Transcendence.Tensor.Diagonal.WirePlan.card_word
D 323-366 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.loom
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Disk.lean`

```text
D 39-39 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane
D 41-41 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.wedge
D 43-46 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.area
D 48-49 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.vertexArea
D 51-51 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.totalArea
D 53-57 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Flow OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Flow.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Flow.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Flow.neg OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Flow.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Flow.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Flow.sum
D 59-61 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Disk
D 63-66 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.OpenLift
D 68-72 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Limited
D 74-80 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.disk_of OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.each OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.preconn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.stub
D 86-86 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.root
D 88-89 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.terminal_root
D 91-92 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.eq_root
D 94-95 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.root_injective
D 97-98 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root
D 100-101 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.disk
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DiskBasic.lean`

```text
D 20-20 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.wedge_zero
D 21-21 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.zero_wedge
D 22-22 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.wedge_self
D 23-23 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.wedge_neg
D 24-24 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.neg_wedge
D 25-25 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.wedge_flip
D 26-26 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.wedge_add
D 27-27 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.add_wedge
E 31-31 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.area_nil
D 32-32 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.area_cons
D 33-33 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.area_singleton
D 34-34 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.area_cons_zero
D 36-43 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.area_append
D 46-49 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.area_append_closed
D 51-53 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.area_cycle
D 55-56 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.area_cons_closed
D 58-64 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.area_reverse
D 66-69 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.sum_map_neg
D 71-76 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.area_map_neg
D 81-81 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.area_concat_zero
D 83-86 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.area_replicate_zero
D 96-97 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Flow.mono
D 101-103 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Flow.zero
D 105-116 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.sum_internal_zero
D 119-125 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.sum_boundary_eq
D 127-131 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Flow.boundary_sum
D 133-142 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Disk.closed
D 144-146 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Disk.limited
D 148-151 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.limited
D 161-163 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.totalArea_eq
D 165-167 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.totalArea_comp
D 169-188 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.flow_rename_iff
D 190-193 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Disk.rename
D 204-215 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.rename
D 235-236 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.embedDart
D 238-239 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.embedStub
D 241-246 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.joinFlip
D 249-257 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.joinFlip_stub
D 259-261 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.joinFlip_other
D 263-265 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.dart_cases
D 267-274 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.stub_cases
D 276-286 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.join
E 288-288 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskBasic___macroRules__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskBasic_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Map_termJ_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskBasic___unexpand_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Map_join_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.termJ
D 290-292 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.join_flip_stub
D 294-296 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.join_flip_other
D 298-306 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.join_inner
D 308-309 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.WiringReach
D 311-335 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.join_reach_iff
D 337-342 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.join_preconn_iff
D 344-349 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.totalArea_sigma
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DiskCable.lean`

```text
D 22-48 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor_induct
D 50-52 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor_const
D 54-55 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableTerm
D 57-59 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableTerm_injective
D 61-62 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableFlip
D 64-66 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableFlip_involutive
D 73-74 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableStub
D 76-77 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableStub_injective
D 79-81 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.joinCables
D 84-87 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.joinCables_flip_stub
D 89-92 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.joinCables_flip_other
D 94-99 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.joinCables_preconn
D 101-117 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.not_mem_cableStub_iff
D 125-132 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.blocks_aux
D 134-153 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.blocks
D 155-167 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.area_rev_neg
D 170-225 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.joinCables_limited
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DiskEuler.lean`

```text
D 33-37 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.cycle_induction
D 39-52 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.potential_exists
D 54-70 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.area_aux
D 72-78 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.area_formula
D 84-85 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.rot
E 87-87 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.rot_apply
D 89-90 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.face
D 92-93 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.face_apply
D 95-100 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.conn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.fixed OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.g OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.inj OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.t
D 106-106 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.boundary
D 108-108 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.mem
D 110-110 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.nodup
D 112-114 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.fixed_of_mem
D 116-117 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.other
D 119-124 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.A
D 126-129 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.B
D 131-132 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.flow_iff
D 134-138 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.C
D 140-142 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.cross
D 144-144 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.deriv
D 146-154 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.flow_deriv
D 156-157 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.toFlow
D 159-170 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.D
D 172-188 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.D_injective
D 190-191 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.single
D 193-196 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.sum_single_port
D 198-199 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.dot_single
D 201-205 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.endSpike
D 207-208 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.B_endSpike
D 210-214 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.spike
D 216-219 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.B_spike
D 220-221 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.endSpike_t
D 223-225 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.spike_t
D 227-230 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.range_single
D 232-237 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.B_surjective
D 243-250 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.totalFormula
D 252-254 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.boundarySum
D 256-261 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.outerFormula
D 263-266 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.discrepancy
D 268-271 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.discrepancy_endSpike
D 273-276 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.discrepancy_spike
D 280-294 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.exact_discrepancy
D 296-297 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.Follows
D 299-338 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.integrate
D 340-355 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.integrated_area
D 357-374 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.disk_iff
D 378-384 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.surj_iff
D 386-396 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.criterion
D 398-406 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.finrank_restrict
D 408-437 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.finrank_A
D 449-454 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.inj OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.key OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.mark OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.perm OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.priority OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.recOn
D 458-458 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.Label
D 462-468 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.Check OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.Check.carry OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.Check.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.Check.here OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.Check.le OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.Check.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.Check.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.Check.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.Check.there
D 470-470 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.finite
D 472-472 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.step
D 474-474 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.orbit
D 475-475 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.orbit_self
D 477-482 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.best
D 484-484 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.root
D 486-486 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.mem
D 488-489 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.optimal
D 491-514 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.next_le
D 516-526 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.root_step
D 527-528 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.root_next
D 530-532 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.root_stop
D 534-545 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.invariant
D 547-548 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.root_root
D 550-550 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.reaches
D 552-552 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.distance
D 554-555 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.distance_spec
D 557-558 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.distance_zero
D 560-570 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.distance_step
D 572-594 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.bounded
D 596-597 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.label
D 598-609 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.valid
D 611-641 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.unique
D 643-644 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.at_root
D 648-649 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.Ordered
D 651-674 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.Ordered.each
D 685-693 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.marked
D 697-707 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.mem_C
D 709-721 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.finrank_C
D 725-740 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.follows_iff
D 742-749 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.criterion_runs
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DiskPanel.lean`

```text
D 22-22 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.mark
D 24-26 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.key
D 28-45 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.runs
E 51-51 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskPanel___macroRules__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskPanel_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PanelChecker_termR_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskPanel___unexpand__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskPanel_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PanelChecker_runs_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.termR
D 53-55 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.mark_eq
D 57-59 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.each_iff
D 61-63 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.CountEq
D 65-93 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.criterion
D 97-97 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.count
D 99-100 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.count_le
D 102-105 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.sum_count
D 107-107 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.Tags
D 108-108 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.Data
D 110-110 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.code
D 112-113 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.nextLabel
D 115-116 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.Generate
D 118-119 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.left
D 121-122 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.right
D 124-126 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.Verify
D 132-133 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.view
E 136-136 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskPanel___macroRules__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskPanel_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PanelChecker_termR_1_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskPanel___unexpand__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskPanel_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PanelChecker_runs_2 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.termR_1
E 137-137 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskPanel___macroRules__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskPanel_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PanelChecker_termE_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskPanel___unexpand__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskPanel_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PanelChecker_view_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.termE
D 141-147 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.generate_iff
D 149-150 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.gen_unique
D 152-176 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.verify
D 182-182 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.alphabet
D 185-201 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.card
D 205-205 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.root
E 207-207 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskPanel___macroRules__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskPanel_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PanelChecker_termLocal_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskPanel___unexpand_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Env_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.termLocal
D 209-210 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.project
D 212-216 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.Fill OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.Fill.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.Fill.lhs OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.Fill.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.Fill.names OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.Fill.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.Fill.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.Fill.rhs OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.Fill.tags
D 218-220 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.Accept
D 226-227 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.loc
D 232-232 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.root_unique
E 234-234 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskPanel___macroRules__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskPanel_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PanelChecker_termL_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskPanel___unexpand__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_DiskPanel_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PanelChecker_loc_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.termL
D 236-256 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.fill_unique
D 258-273 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.fill_sound
D 277-297 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.cert
D 301-302 OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assemblyStep
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DiskRouting.lean`

```text
D 27-28 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.pair
D 30-36 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Flow.pair
D 38-42 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.list_sum_pair
D 44-50 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Routing OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Routing.agree OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Routing.area_eq OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Routing.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Routing.flow OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Routing.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Routing.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Routing.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Routing.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Routing.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Routing.route
D 52-65 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.exists_assign
D 67-79 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Routing.openLift
D 84-84 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.Endo
D 86-96 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.Partial OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.Partial.agree OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.Partial.areas OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.Partial.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.Partial.inside OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.Partial.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.Partial.neg OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.Partial.nodup OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.Partial.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.Partial.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.Partial.sum OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.Partial.used
D 98-105 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.partial_empty
D 108-125 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.partial_singleton
D 129-144 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.Partial.rotate
D 146-153 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.Partial.front
D 159-175 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.setEdge
D 177-273 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.Partial.insert
D 278-307 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.partial_univ
D 312-318 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.sum_map_ite_filter
D 320-328 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.area_map_ite_filter
D 332-335 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Route.wipe
D 340-378 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.exists_routing
D 384-392 OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assemblyStep
D 407-407 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.Skew
D 408-409 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.Balanced
D 411-414 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.LowRank
D 416-456 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.representatives
D 458-554 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.contraction
D 582-586 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.slots
D 588-592 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.slots_vanish
D 600-623 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.colors_count
D 626-635 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.slots_many
D 639-645 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.RowOk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.RowOk.area_sq OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.RowOk.blue OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.RowOk.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.RowOk.diagonal OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.RowOk.green OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.RowOk.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.RowOk.outside OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.RowOk.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.RowOk.recOn
D 648-655 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.RowOk.skip
D 657-708 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.row_push
D 710-727 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.rows
D 729-735 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.area_axis
D 737-741 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.checks
D 745-808 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.slot_bound
D 812-826 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.length_bound
D 834-852 OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DiskSpec.lean`

```text
D 18-22 OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.order OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.recOn
D 24-26 OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.sparse
D 28-31 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.sparse
D 33-48 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert.alphabet OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert.card OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert.finite OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert.name OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert.rooted OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert.sound OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert.test OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert.valid
D 52-53 OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.scheme
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DiskWindow.lean`

```text
D 18-29 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.G OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.V OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.conn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.finite OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.fixed OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.inj OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.nonempty OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.sep OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.stub OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.term_fixed OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.terminal
D 41-47 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Subs OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Subs.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Subs.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Subs.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Subs.refl OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Subs.replace
D 50-55 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Admissible OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Admissible.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Admissible.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Admissible.neg OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Admissible.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Admissible.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Admissible.sum OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Admissible.val
D 57-65 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.admissible_iff
D 68-81 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Subs.pull
D 83-87 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Subs.exists_iff
D 89-94 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Subs.unique
D 103-105 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.glue
D 107-108 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.terminals
D 110-110 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.embedStub
D 112-114 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.flip_stub
D 116-118 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.flip_other
D 120-123 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.flip_term
D 125-127 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.glue_preconn_iff
D 129-180 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.flow_iff
D 184-218 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.glue_subs
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Final.lean`

```text
D 22-25 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
D 27-27 OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA
D 29-29 OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB
D 31-41 OAI.NumberTheory.Transcendence.Tensor.Diagonal.diagonal_impossible
D 43-52 OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assemblyStep
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarExpand.lean`

```text
D 37-45 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.K OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.M OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.a OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.apos OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.kpos OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.recOn
D 47-48 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.patchBits
D 54-55 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.rate
D 57-58 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.q
D 60-61 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.damage
D 63-64 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.B
D 66-67 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.F
D 69-71 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.C
D 73-74 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.L
D 76-77 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.H
D 79-80 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.bits
D 82-83 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.qpos
D 85-88 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.bpos
D 90-90 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.rate_pos
D 92-92 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.ML
D 94-94 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.lpos
D 96-96 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.LH
D 98-99 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.low
D 101-102 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.high
D 104-104 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.low_le_one
D 112-117 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.GateOK OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.GateOK.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.GateOK.limit OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.GateOK.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.GateOK.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.GateOK.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.GateOK.slope OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.GateOK.top OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.GateOK.zero
D 119-122 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.GateOK.nonpos
D 124-126 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Field4 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Field4.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Field4.ctorElim OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Field4.exponent OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Field4.exponent.elim OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Field4.low OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Field4.low.elim OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Field4.neg OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Field4.neg.elim OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Field4.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Field4.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Field4.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Field4.vol OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Field4.vol.elim OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.instDecidableEqField4
D 128-129 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.instFintypeField4
D 131-131 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Extended
D 133-135 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.extended_card
D 137-142 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.four
D 144-149 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.four_bound
D 155-158 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.gate
D 160-161 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.tariff
D 163-164 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.depth
D 166-177 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.gate_ok
D 183-186 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.exponent_sum
D 188-189 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.sum_low
D 191-192 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.sum_high
D 194-201 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.forall_fields
D 203-213 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.accept_sum
D 221-224 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.allowance
D 226-234 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.AltBounds OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.AltBounds.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.AltBounds.heat OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.AltBounds.lower OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.AltBounds.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.AltBounds.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.AltBounds.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.AltBounds.shrink OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.AltBounds.size OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.AltBounds.small OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.AltBounds.states OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.AltBounds.upper
D 236-239 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.wide
D 241-253 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.cooled
D 255-289 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.cooled_shrink
D 291-306 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.cooled_bounds
D 313-335 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.fresh
D 337-348 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.mild
D 350-386 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.fresh_bounds
D 392-392 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.CanPatch
D 394-410 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.alternatives
D 412-420 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.alt OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.charge OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.count OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.exact_expansion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.ready OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.recOn
D 422-426 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.catalog
D 430-431 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.buffer
D 439-450 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.size
D 452-462 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.tiles
D 465-479 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.full_records
D 481-489 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.records
D 491-500 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.desc_mass
D 502-511 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.desc_cost
D 513-538 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.charge_bound
D 540-552 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.well
D 557-563 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.factor_bound
D 565-567 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.factor_old
D 569-571 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.factor_alt
D 573-576 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.factor_count
D 585-623 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.joint_value
D 625-650 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.joint_shrink
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarKnit.lean`

```text
D 24-46 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.K OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.R OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.bit OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.charge OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.finite OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.heat OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.pos OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.sock OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.sound OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.terminal
D 54-56 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.roots
D 58-60 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Exposes
D 62-66 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Valid OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Valid.bal OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Valid.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Valid.exposes OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Valid.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Valid.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Valid.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Valid.roots
D 68-71 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Cfg OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Cfg.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Cfg.ext OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Cfg.ext_iff OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Cfg.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Cfg.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Cfg.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Cfg.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Cfg.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Cfg.rows OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Cfg.valid
D 73-75 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.cost
D 79-81 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.exposes_tab
D 83-88 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Valid.nonempty
D 90-95 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Valid.sound
D 97-100 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Valid.exists_match
D 102-105 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Valid.sock_inj
D 107-111 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Valid.inj
D 113-115 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Valid.nodup
D 117-122 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.instFintypeCfg
D 124-128 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.roots_eq_of_panel
D 130-143 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.existsUnique_valid
D 147-150 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.cheap OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.toKnit OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.wt
D 152-153 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.weight
D 155-159 OAI.NumberTheory.Transcendence.Tensor.Diagonal.CostGate OAI.NumberTheory.Transcendence.Tensor.Diagonal.CostGate.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.CostGate.limit OAI.NumberTheory.Transcendence.Tensor.Diagonal.CostGate.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.CostGate.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.CostGate.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.CostGate.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.CostGate.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.CostGate.slope OAI.NumberTheory.Transcendence.Tensor.Diagonal.CostGate.τ
D 165-166 OAI.NumberTheory.Transcendence.Tensor.Diagonal.CostGate.Accept
D 168-169 OAI.NumberTheory.Transcendence.Tensor.Diagonal.CostGate.exponent
D 177-183 OAI.NumberTheory.Transcendence.Tensor.Diagonal.bundleValue
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarProject.lean`

```text
D 29-31 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.mass
D 33-42 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.bit OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.charge OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.compatible OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.forget OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.heat OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.terminal
D 48-50 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.matches_of
D 54-59 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.bal_of
D 61-63 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.cost_map
D 65-67 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.mass_map
D 69-71 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.roots_map
D 73-75 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.exposes_map
D 77-83 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.valid_iff
D 85-86 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.cfg
E 88-88 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.rows_cfg
D 90-120 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.equiv_fiber
D 122-135 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.bijective_cfg
D 142-145 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.Refines OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.Refines.bijective OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.Refines.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.Refines.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.Refines.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.Refines.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.Refines.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.Refines.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.Refines.toProj OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.Refines.wt
D 149-151 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.Refines.weight_map
D 155-162 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.Refines.value
D 170-184 OAI.NumberTheory.Transcendence.Tensor.Diagonal.code_one
D 186-212 OAI.NumberTheory.Transcendence.Tensor.Diagonal.code_two
D 214-217 OAI.NumberTheory.Transcendence.Tensor.Diagonal.SameMatches
D 219-244 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Socket.recode
D 246-250 OAI.NumberTheory.Transcendence.Tensor.Diagonal.SameMatches.match_iff
D 254-267 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.trim
D 269-269 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim
D 271-274 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.card_trim_key
D 276-278 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.same_trim
D 280-292 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.trimRefines
D 297-298 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Socket.pair
D 300-303 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Socket.pair_swap
D 305-309 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Deck OAI.NumberTheory.Transcendence.Tensor.Diagonal.Deck.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Deck.cheap OAI.NumberTheory.Transcendence.Tensor.Diagonal.Deck.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Deck.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Deck.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Deck.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Deck.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Deck.rule OAI.NumberTheory.Transcendence.Tensor.Diagonal.Deck.toKnit
D 315-333 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Deck.full
D 335-341 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Deck.proj
D 345-351 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Deck.match_full
D 355-357 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Deck.weight
D 359-365 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Deck.lift_weight
D 367-371 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Deck.sigma_decompose
D 374-405 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Deck.weight_eq
D 417-429 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.sum_pi_fiber
D 431-432 OAI.NumberTheory.Transcendence.Tensor.Diagonal.CostGate.coeff
D 434-450 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Deck.bundle_eq
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarReplace.lean`

```text
D 45-55 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Id OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.guarantee OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.name OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.own OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.part OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.peer OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.toDeck
D 62-62 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.outer
D 64-69 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.outer_iff
D 71-84 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Layout OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Layout.W OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Layout.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Layout.cross OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Layout.id OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Layout.inside OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Layout.k OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Layout.leader OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Layout.lift OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Layout.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Layout.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Layout.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Layout.part OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Layout.pos OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Layout.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Layout.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Layout.row OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Layout.small OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Layout.term
D 86-88 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.ext OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.ext_iff OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.rows OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.spec
D 96-96 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.layout
D 98-98 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.k
D 99-99 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.W
D 100-100 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.row
D 102-102 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.tab_row
D 104-105 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.edge
D 107-107 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.rule
D 109-109 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.size
D 110-110 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.terms
D 111-111 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.mass
D 112-112 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.cost
D 114-115 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.card
D 117-117 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.small
D 119-121 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.k_le
D 123-123 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.size_pos
D 125-127 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.terms_zero
D 129-130 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.k_pos
D 135-136 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.card_desc
D 138-138 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.instFiniteDesc
D 142-213 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.realize
D 215-216 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.flat
D 218-240 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.cover
D 248-248 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.arity
D 250-250 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.windows
D 252-252 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.present
D 254-258 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.tab_present
D 260-262 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.terminal_present
D 264-264 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.stubs
D 266-269 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.cross
D 271-274 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.glue_match
D 278-288 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.bal_flat
D 292-301 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.id_injective
D 303-304 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.desc_injective
D 307-319 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.filter_flat
D 324-337 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.mem_flat
D 339-341 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.nodup
D 343-348 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.unique
D 352-360 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.I OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.d OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.finite OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.fits OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.inv OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.rows OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.φ
D 364-368 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.exhibit
D 374-374 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.valid
D 376-376 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.inj
D 378-379 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.tab
D 381-383 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.tab_unique
D 385-385 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.disk
D 387-388 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.realized
D 390-392 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.panel
D 394-395 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.stubs_inj
D 397-399 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.size
D 401-404 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.parts
D 406-408 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.terms
D 410-411 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.mass
D 413-414 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.cost
D 416-428 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.bound
D 430-430 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.Data
D 432-434 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.data_card
D 438-439 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.value
D 441-444 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.weight
D 458-467 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.W OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.bit OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.cheap OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.e OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.heat OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.obs OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.rule OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.subs
D 473-473 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.size
D 475-475 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.mass
D 477-478 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Alt.value
D 482-485 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.alt OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.charge OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.count OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.recOn
D 491-491 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.J
D 493-493 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.Tag
D 495-495 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.win
D 497-497 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.edge
D 499-499 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.R
D 501-501 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.bit
D 503-503 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.terminal
D 505-505 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.sock
D 507-508 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.before
D 510-511 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.after
D 513-514 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.pack
D 516-519 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.bal_after
D 521-528 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.obs_after
D 530-531 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.pack_after
D 533-535 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.after_pack
D 537-557 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.sound_valid
D 559-581 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.sound
D 584-596 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.output
D 598-605 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.valid_after
D 607-609 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.back
D 615-615 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.Choices
D 617-617 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.tag
D 619-619 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.tags
D 621-623 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.before_tags
D 625-629 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.expand
D 631-634 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.back_expand
D 636-642 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.lift_multiset
D 644-648 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.surj
D 650-657 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.injective
D 659-663 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.equiv
D 671-676 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.charge_cases
D 678-685 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.cost_tag
D 690-696 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.size
D 698-704 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.mass
D 706-710 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.cost
D 712-719 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Catalog.weight
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarReset.lean`

```text
D 35-42 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Well OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Well.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Well.charge OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Well.heat OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Well.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Well.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Well.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Well.records OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Well.size
D 44-47 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Well.card
D 49-62 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Ready OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Ready.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Ready.charge OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Ready.clean OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Ready.heat OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Ready.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Ready.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Ready.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Ready.size OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Ready.small OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Ready.states OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Ready.vocabulary
D 64-70 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.overhead
D 72-77 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.overhead_mono
D 83-92 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.cert OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.max_clean OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.max_send OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.same OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.send OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.sep OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.well
D 98-100 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.Profile
D 102-104 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.profile
D 106-106 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.Label
D 108-110 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.test
D 112-112 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.Tile
D 114-114 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.data
D 116-116 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.terminal
D 118-118 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.name
D 120-120 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.part
D 122-122 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.sock
D 124-127 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.rule
D 131-134 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.realize
D 136-139 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.pass
D 141-163 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.sound
D 165-185 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.unique_lift
D 189-209 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.deck
D 211-217 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.proj
D 219-225 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.full_ext
D 227-243 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.refines
D 245-246 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.deck_heat
D 248-254 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.states
D 256-276 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.footprint
D 278-305 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Reset.ready
D 310-339 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.reset
D 343-351 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.card_semidirect
D 357-358 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.socket
D 360-362 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.socket_match
D 364-365 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.socket_inj
D 367-374 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.uniform
D 376-392 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.canonical
D 394-394 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.R
D 396-397 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.sock
D 401-411 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.canonical_of
D 415-435 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.kit
D 437-442 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.rows_map
D 444-444 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.Assignment
D 446-446 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.tile
D 448-450 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.Good
D 452-464 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.good_iff
D 466-474 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.tile_exists
D 476-501 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.value
D 503-506 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.size
D 508-511 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.mass
D 513-523 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.well
D 525-530 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.cost
D 532-532 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.gate
D 540-541 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.volume
D 543-544 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.bill
D 546-549 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.size_le_volume
D 554-555 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.volume_proj
D 557-558 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.bill_proj
D 561-567 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Budgeted
D 571-577 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Budgeted.of_proj
D 579-590 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Budgeted.on_deck
D 592-593 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.card_le_terms
D 600-608 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.bundle
D 610-616 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Init.budgeted
D 620-637 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Ready.count
D 639-650 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Well.tiny_trim
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarSocket.lean`

```text
D 32-35 Multiset.tab
D 37-39 Multiset.tab_def
D 41-45 Multiset.tab_eq_sum
D 47-49 Multiset.prod_tab Multiset.sum_tab
D 57-59 Multiset.map_tab
D 61-63 Multiset.mem_tab
D 65-68 Multiset.card_tab
D 70-72 Multiset.nodup_tab
D 74-78 Multiset.count_tab
D 80-84 Multiset.tab_reindex
D 86-96 Multiset.tab_eq_iff
D 100-105 Multiset.exists_tab
D 107-114 Multiset.exists_tab_of_map_eq
D 116-122 Multiset.tab_ext
D 124-129 Multiset.tab_sigma
D 131-136 Multiset.tab_prod
D 138-142 Multiset.filter_tab
D 144-165 Multiset.tab_involutive
D 171-171 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Socket
D 175-176 OAI.NumberTheory.Transcendence.Tensor.Diagonal.InBal
D 178-180 OAI.NumberTheory.Transcendence.Tensor.Diagonal.sockets
D 182-184 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bal
D 186-188 OAI.NumberTheory.Transcendence.Tensor.Diagonal.onPorts
D 190-192 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Match
D 199-203 OAI.NumberTheory.Transcendence.Tensor.Diagonal.InBal.map
D 205-212 OAI.NumberTheory.Transcendence.Tensor.Diagonal.inBal_map
D 214-223 OAI.NumberTheory.Transcendence.Tensor.Diagonal.InBal.filter
D 225-230 OAI.NumberTheory.Transcendence.Tensor.Diagonal.inBal_count
D 232-238 OAI.NumberTheory.Transcendence.Tensor.Diagonal.inBal_tab
D 240-243 OAI.NumberTheory.Transcendence.Tensor.Diagonal.sockets_tab
D 245-248 OAI.NumberTheory.Transcendence.Tensor.Diagonal.bal_tab
D 250-253 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Match.unique
D 255-259 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Match.rename
D 263-264 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Env.sock
D 266-278 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.match_env
D 280-282 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.match_env_of
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarSpec.lean`

```text
D 34-42 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.G OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.V OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.bit OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.finite OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.panel OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.rule OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.terminal
D 50-52 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.Small OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.Small.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.Small.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.Small.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.Small.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.Small.size OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.Small.small
D 54-56 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.Small.mono
D 59-65 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.value
D 71-76 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Tiny OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Tiny.alphabet OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Tiny.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Tiny.charge OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Tiny.finiteKey OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Tiny.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Tiny.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Tiny.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Tiny.records
D 78-102 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.D OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.bounds OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.costGate OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.dim OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.finite OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.kit OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.limit OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.near OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.slope OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.tiny
D 108-119 OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasCompression
D 121-122 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean`

```text
D 37-39 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.Fiber
D 44-45 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.Parts
D 47-47 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.desc
D 49-49 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.J
D 51-51 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.Choices
D 53-53 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.alt
D 55-57 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.equiv
D 59-61 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.nextTuple
D 63-63 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.Data
D 67-69 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.parts_le
D 71-73 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.sum_mass
D 75-77 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.sum_terms
D 79-81 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.sum_cost
D 83-85 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.arity
D 87-95 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.data_count
D 97-100 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.volume_next
D 105-111 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.bill_next
D 113-118 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.accept_next
D 120-126 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.weight_old
D 128-134 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.weight_next
D 137-159 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.fiber
D 161-177 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.bound_next
D 181-187 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.descend
D 191-197 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.bounds
D 199-210 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.budgeted
D 213-221 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.sum_near
D 223-256 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Step.near
D 266-267 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.area
D 269-269 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.width
D 271-271 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.cap
D 273-273 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.dim
D 275-275 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.terminals
D 277-278 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.quota
D 280-296 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.basic OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.buffer OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.depth OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.dimensions OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.final_cap OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.final_width OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.initial OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.labels OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.patch OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.reserve OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.shrink
D 300-303 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.width_mono
D 305-306 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.start_width
D 308-311 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.area_mono
D 313-317 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.cap_mono
D 319-319 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.dim_mono
D 321-325 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.quota_anti
D 327-329 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.quota_pos
D 331-333 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.quota_step
D 335-336 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.quota_end
D 343-347 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.quota_drop
D 349-353 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.quota_start
D 355-358 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.terminals_le_quota
D 360-361 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.basic_width
D 363-370 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.buffer_le_cap
D 372-375 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.labels_ok
D 377-383 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.depth_ok
D 397-411 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Stage OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Stage.D OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Stage.G OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Stage.U OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Stage.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Stage.dim_le OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Stage.finite OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Stage.invariant OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Stage.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Stage.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Stage.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Stage.ok OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Stage.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Stage.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Stage.well
D 420-438 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.start
D 440-483 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.advance
D 485-507 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.finish
D 509-527 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Plan.compress
D 534-534 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.large
D 536-537 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.large_T
D 539-542 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.large_B
D 544-546 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Cost
D 552-553 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Cost.const
D 555-558 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Cost.B
D 560-579 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Cost.budget
D 581-583 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Cost.add
D 585-587 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Cost.mul
D 589-593 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Cost.pow_aux
D 595-596 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Cost.pow
D 598-599 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Cost.powT
D 602-608 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Cost.below
D 610-612 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Cost.close
D 615-618 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.dim_bound
D 620-623 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.width_end
D 625-631 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.width_slack
D 633-643 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.initial_slack
D 644-645 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.area_cost
D 647-648 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.cap_cost
D 650-663 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.label_slack
D 665-674 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.depth_slack
D 675-696 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.plan
D 703-711 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarZipper.lean`

```text
D 39-55 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Match.transfer
D 57-70 OAI.NumberTheory.Transcendence.Tensor.Diagonal.sockets_count
D 72-79 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bal.count_eq
D 81-82 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Fits
D 89-90 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Inside
D 92-98 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.dart_cases
D 100-103 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.flip_out
D 105-106 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Stubs
D 110-111 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Vert
D 112-113 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.inc
D 115-121 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.embedStub_injective
D 123-132 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.stub_bijective
D 134-144 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.inBal_boundary
D 146-164 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.match_glue_iff
D 175-176 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.rows
D 178-178 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.Key
D 180-180 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.external
D 182-183 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.external_injective
D 186-190 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.socket
D 192-193 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.sock
D 195-198 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.socket_stub
D 200-202 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.inside
D 204-212 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.socket_unique
D 214-221 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.count_eq
D 223-224 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.leader
D 227-229 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.pack
D 234-247 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.count_pack
D 249-264 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.count_flat
D 266-270 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.pack_flat
D 272-277 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.flat_pack
D 285-285 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.windows
D 287-287 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.present
D 289-292 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.tab_present
D 294-294 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.stubs
D 296-299 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.sock_stub
D 301-308 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.matches_glue
D 310-327 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.balanced
D 329-333 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.injective_present
D 335-352 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Zipper.injective_sock
D 362-366 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Boundary OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Boundary.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Boundary.ext OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Boundary.ext_iff OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Boundary.fits OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Boundary.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Boundary.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Boundary.msg OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Boundary.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Boundary.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Boundary.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Boundary.small
D 372-372 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Boundary.get
D 374-380 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Boundary.code
D 382-384 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Boundary.instFintypeOfFinite
D 386-393 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.Boundary.card
D 399-422 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.match_filter
D 424-426 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.part
D 430-449 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.factor
D 451-460 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.deck_factor
D 468-471 OAI.NumberTheory.Transcendence.Tensor.Diagonal.observations
D 476-480 OAI.NumberTheory.Transcendence.Tensor.Diagonal.mem_observations
D 482-493 OAI.NumberTheory.Transcendence.Tensor.Diagonal.observations_eq_zero
D 495-502 OAI.NumberTheory.Transcendence.Tensor.Diagonal.count_observations
D 504-507 OAI.NumberTheory.Transcendence.Tensor.Diagonal.observations_map
D 509-513 OAI.NumberTheory.Transcendence.Tensor.Diagonal.observations_tab
D 515-517 OAI.NumberTheory.Transcendence.Tensor.Diagonal.observations_bind
D 525-525 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.obs
D 527-527 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.terms
D 529-531 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.roots_obs
D 533-539 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.exposes_obs
D 541-546 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.valid_obs
D 548-550 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.terms_zero
D 552-563 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Valid.terms
D 565-568 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.terms_bind
D 570-573 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.mass_bind
D 575-578 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.cost_bind
D 580-587 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.card_le_mass
D 595-607 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.finite_card_list
D 609-614 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.finite_card_soup
D 616-630 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.read_list
D 632-649 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.card_lists
D 651-663 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.card_soups
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Host.lean`

```text
D 37-38 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header
D 40-40 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Invoc
D 42-42 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pidCodec
D 43-43 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pinCodec
D 44-44 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.headerCodec
D 45-45 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cablesCodec
D 46-46 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.invocCodec
D 54-56 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.run
D 58-61 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Fast OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Fast.bound OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Fast.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Fast.digits OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Fast.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Fast.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Fast.recOn
D 65-68 OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostCargo.lean`

```text
D 40-41 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span
D 43-44 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch
D 46-46 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.pow_ch
D 48-48 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Label
D 49-49 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.labelCodec
D 51-52 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Box
D 53-53 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.boxCodec
D 55-57 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Addr
D 58-58 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.addrCodec
D 60-60 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Amt
D 61-61 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.amtCodec
D 63-65 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.addr OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.amt OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.recOn
D 67-71 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.letterEquiv
D 73-73 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.letterCodec
D 77-79 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.threshold
D 81-81 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.limit
D 83-83 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.limit_nonneg
D 85-87 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.limit_small
D 89-90 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.charge
D 92-92 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.charge_self
D 93-93 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.charge_eq_zero
D 95-97 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Fits
D 101-102 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.rank
D 104-109 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder
D 111-113 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.key_mono
D 115-117 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.addr_middle
D 121-121 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter
D 124-128 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.prod_flatten OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.sum_flatten
D 132-132 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.b
D 133-133 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.accBits
D 134-134 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.Acc
D 135-135 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.accCodec
D 137-137 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.Bundle
D 138-138 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.bundleCodec
D 140-142 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.Cut
D 146-149 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.Step
D 154-164 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.running
D 166-174 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.reset_left
D 176-204 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.recurrence
D 206-216 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.reset_right
D 218-225 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.total_at_cut
D 227-240 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.exists_cut
D 242-271 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.steps_iff
D 277-277 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.sortNet
D 278-278 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.shiftNet
D 280-280 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.CargoBlock
D 281-281 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.AccBlock
D 283-283 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.Cert
D 285-287 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.certCodec
D 289-290 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.bundle
D 292-296 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.Check
D 301-301 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.sorted
D 303-303 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.totals
D 305-306 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.message
D 308-309 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.cert
D 311-315 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.fits_sorted
D 317-321 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.flatten_message
D 323-332 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.pass_iff
D 334-352 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.check_iff
D 359-360 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.fast_word_fin
D 366-367 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.fast_label
D 369-370 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.fast_box
D 372-375 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.fast_addr
D 377-378 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.fast_amt
D 380-381 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.fast_letter
D 385-386 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.fast_acc
D 388-389 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.fast_bundle
D 391-391 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.sort_depth
D 392-392 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.sh_depth
D 394-398 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.fast_cert
D 405-408 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.bit_threshold
D 410-412 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.digits_limit
D 414-418 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.easy_letter_iff
D 422-433 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.test_letter_le
D 439-464 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.test_step
D 466-483 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.test
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostCodec.lean`

```text
D 25-25 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid_len
D 27-30 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pin_len
D 32-35 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.header_len
D 37-37 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cables_len
D 39-40 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_pidCodec
D 42-45 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_pinCodec
D 47-48 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_headerCodec
D 50-51 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_cablesCodec
D 53-54 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_invocCodec
D 56-61 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.easy_neighbor
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostNetwork.lean`

```text
D 42-42 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Pos
D 44-44 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Block
D 46-47 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.blockCodec
D 49-50 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBit_hi
D 52-54 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.pos_ext
D 56-59 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.bitEquiv
D 61-61 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.site
D 63-65 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.site_testBit
D 67-69 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.xorBit_bit
D 71-79 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.site_neighbor
D 81-82 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.slot
D 84-87 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.slot_val
D 89-90 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.flatten
D 92-94 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.flatten_slot
D 98-108 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.bit_slot
D 110-110 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Dir
D 112-113 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.look
E 115-115 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.look_none
D 117-117 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.star
D 119-121 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.partnerIndex
D 123-135 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.xorBit_slot
D 137-139 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.test_all_fin
D 141-143 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.fast_pi_fin
D 147-154 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.dir OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.run OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.succ OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.upd OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.zero
D 158-159 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.output
D 163-163 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.Trace
D 165-166 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.traceCodec
D 168-170 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.trace
D 172-178 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.Check
D 180-188 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.trace_check
D 190-199 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.check_iff
D 201-201 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.last
D 203-204 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.last_trace
D 212-213 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.testCost
D 217-219 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.fast_trace
D 221-224 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.Quick
D 226-233 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.test
D 239-245 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.sorter
D 250-252 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.sorter_output
D 254-256 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.sorter_depth
D 258-260 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.sorter_monotone
D 262-265 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.sorter_sum
D 267-272 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.sorter_eq_iff
D 274-291 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.sorter_quick
D 294-296 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.CheckSorted
D 298-312 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.checkSorted_iff
D 314-322 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.test_sorted
D 328-330 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.prev
D 336-337 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Shift.Owe
D 339-349 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Shift.owe_succ
D 351-364 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Shift.borrow
D 366-370 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Shift.owe_xor_iff
D 372-373 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Shift.source
D 375-377 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Shift.source_test
D 379-381 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Shift.source_zero
D 383-388 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Shift.source_last
D 390-405 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Shift.source_succ
D 412-421 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.shift
D 423-423 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.shift_depth
D 425-427 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.shift_output
D 429-435 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.test_owe
D 437-441 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.shift_quick
D 443-450 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.test_slot_zero
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostPacket.lean`

```text
D 46-47 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Weight
D 49-51 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.wt_abs
D 53-54 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity
D 55-55 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Notes
D 56-57 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.notesCodec
D 59-63 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Payload OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Payload.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Payload.label OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Payload.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Payload.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Payload.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Payload.notes OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Payload.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Payload.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Payload.special OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Payload.wt
D 65-69 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.payloadEquiv
D 71-73 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.payloadCodec
D 75-76 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Data
D 78-79 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.dataCodec
D 81-82 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget
D 84-85 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate
D 87-87 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Script
D 88-88 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.scriptCodec
D 90-92 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet.body OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Packet.script
D 94-98 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.packetEquiv
D 100-101 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.packetCodec
D 103-103 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket
D 104-104 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
D 106-109 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.fast_payload
D 111-113 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.fast_packet
D 115-116 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.fast_data
D 118-118 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests
D 120-122 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests_le
D 124-129 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.width_le
D 131-132 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.qh
D 134-134 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.pow_qh
D 136-137 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Seat
D 139-140 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.seat_card
D 142-142 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Plan
D 144-144 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Plans
D 146-147 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.planCodec
D 149-152 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.fast_plan
D 156-157 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.request
D 159-160 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Allowed
D 162-163 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.notesAmt
D 165-166 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.header
D 168-170 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.tag
D 172-174 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ordinary
D 176-176 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queue
D 178-179 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.weight
D 181-182 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.weights
D 184-185 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Permitted
D 187-191 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Admissible OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Admissible.box OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Admissible.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Admissible.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Admissible.permitted OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Admissible.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Admissible.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Admissible.sorted OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Admissible.special
D 193-195 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.score
D 197-204 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.weight_abs
D 208-208 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.zeroAmt
D 209-209 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.oneAmt
D 210-210 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.credit
D 212-213 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Posts
D 215-219 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.post
D 221-223 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.give
D 225-225 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.AllPosts
D 227-229 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.raw
D 231-236 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.allot
D 238-240 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.letters
D 242-243 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.cargo
D 245-246 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.balance
D 248-260 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.sum_letters
D 266-271 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.balance_box
D 273-276 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.balance_special
D 278-278 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Reqs
D 280-281 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.req
D 283-284 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.hits
D 286-298 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.balance_pid
D 300-303 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.reqs_card_le
D 305-328 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.permitted_iff
D 330-343 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.admissible_iff
D 351-359 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.easy_payload_iff
D 361-365 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.easy_packet_iff
D 367-377 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.easy_post
D 381-392 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.easy_raw
D 394-403 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.easy_letters
D 405-407 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.easy_ordinary
D 409-415 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.digits_weight
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostSimulate.lean`

```text
D 39-42 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.data OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.small
D 49-52 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.box
D 54-55 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.box_injective
D 62-64 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.notes
D 66-71 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.notes_box
D 73-75 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.notes_outside
D 77-84 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.easy_notes
D 88-88 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.rowEm
D 89-89 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.extEm
D 93-93 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.unit
D 95-99 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.blank
D 101-102 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.blank_notes
D 104-105 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.opposite
D 107-108 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.three
D 110-111 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.exponent
D 113-118 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.row
D 120-121 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.padded
D 123-126 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.row_ne
D 128-134 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.padded_injective
D 136-136 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.base
D 138-140 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.cap
D 142-144 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.pin
D 146-150 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.exterior
D 152-154 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Legal
D 158-166 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.easy_three
D 168-172 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.easy_row
D 174-183 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.easy_exterior
D 185-212 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.test_legal
D 216-220 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.input OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.ok OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.scripts
D 222-226 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.exists_session
D 232-233 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.ord
D 235-236 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.ext
D 238-249 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.allowed_none
D 251-259 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.allowed_some
D 261-262 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.ord_injective
D 264-264 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.Tape
D 266-269 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.plans
D 273-276 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.permitted_plans
D 278-285 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.plans_surj
D 289-293 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.queue_plans
D 295-299 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.plans_injective
D 305-317 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.prod_plans
D 319-323 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.sum_plans
D 325-329 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.weights_plans
D 331-344 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.box_plans
D 346-355 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.box_outside
D 357-357 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.tally
D 359-367 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.tally_eq
D 369-386 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.tally_spec
D 388-389 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.Pinned
D 391-408 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.admissible_plans
D 412-412 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.Good
D 414-422 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.score_eq
D 424-441 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.score_pinCounts
D 443-447 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.diagonal
D 452-457 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostVerify.lean`

```text
D 29-29 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet
D 31-31 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.State
D 32-33 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.stateCodec
D 35-35 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Star
D 37-37 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Site
D 38-39 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.siteCodec
D 43-46 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Check
D 49-50 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.sign
D 52-56 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.sign_abs
D 58-58 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.States
D 63-64 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.stateTerm
D 66-67 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Passed
D 69-70 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.certify
D 72-84 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.passed_iff
D 86-94 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.transport
D 96-111 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.state_count
D 120-120 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queue_depth
D 122-126 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.fast_state
D 128-131 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.fast_site
D 133-134 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.length_ok
D 136-150 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.test_pass
D 152-157 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.digits_sign
D 169-174 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.pair
D 176-182 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.pair_rev
D 184-185 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.index
D 187-189 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.pair_index
D 191-193 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.pair_rev_index
D 195-196 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.middle
D 198-203 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.pair_middle
D 205-206 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.pack
D 208-209 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.encode
D 211-221 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.easy_encode
D 223-229 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.easy_decode
D 231-231 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.hot
D 233-237 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.pack_ne_hot
D 240-243 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.table
D 245-246 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.verifier
D 248-251 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.table_pack
D 253-255 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.table_hot
D 257-266 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.in_support
D 268-273 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.table_abs
D 275-285 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.verifier_fast
D 289-290 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.hotWire
D 292-297 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.wire
D 299-300 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.wire_ne
D 302-310 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.wire_injective
D 312-342 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.wire_cases
D 344-346 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.wireCases
D 348-353 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.wireCases_injective
D 355-372 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.verifier_count
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Jobs.lean`

```text
D 41-45 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.fiber
D 47-51 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.total
D 55-56 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.mem_fiber
D 58-62 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.fiber_injective
D 64-71 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.fiber_pure
D 73-77 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.fiber_sum
D 79-82 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.fiber_sum_hit
D 84-87 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.fiber_sum_miss
D 97-98 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.Distinct
D 100-101 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.Choices
D 103-105 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.aggregate
D 109-114 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.Faithful OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.Faithful.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.Faithful.inj OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.Faithful.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.Faithful.ne OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.Faithful.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.Faithful.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.Faithful.separates OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.Faithful.tagged
D 123-125 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.Faithful.read
D 127-130 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.Faithful.read_miss
D 132-142 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.Faithful.detects
D 144-149 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.Faithful.profile_eq
D 151-157 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.Faithful.choices_inj
D 159-184 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.Faithful.realizes
D 186-230 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.Faithful.tally
D 232-258 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.Faithful.tally_prod
D 268-275 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.ext OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.ext_iff OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.index OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.key OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.packets OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.recOn
D 281-281 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.Slots
D 283-283 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.length
D 285-285 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.volume
D 287-291 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.instFinite
D 293-298 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.serialize
D 300-302 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.mem_serialize
D 304-305 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.serialize_card
D 307-324 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.serialize_inj
D 326-356 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Capsule.profile_bound
D 369-370 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.contents
D 372-376 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.mem_contents
D 378-381 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.contents_equiv
D 391-395 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.total_contents
D 397-399 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.prod_contents
D 401-410 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.sum_eq_of_contents_eq
D 414-430 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.contents_inj_aux
D 432-434 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.contents_inj
D 437-449 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.exists_contents_eq_aux
D 451-457 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.exists_contents_eq
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Map.lean`

```text
D 24-24 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Port
D 25-25 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Dart
D 29-29 OAI.NumberTheory.Transcendence.Tensor.Diagonal.onDart
D 31-33 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.ext OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.ext_iff OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.flip OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.involutive OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.recOn
D 35-39 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Env OAI.NumberTheory.Transcendence.Tensor.Diagonal.Env.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Env.ext OAI.NumberTheory.Transcendence.Tensor.Diagonal.Env.ext_iff OAI.NumberTheory.Transcendence.Tensor.Diagonal.Env.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Env.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Env.nbr OAI.NumberTheory.Transcendence.Tensor.Diagonal.Env.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Env.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Env.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Env.self
D 41-41 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Env.map
D 48-50 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Env.equiv
D 52-52 OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteEnv
D 54-55 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Env.card
D 61-61 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.flip_flip
D 63-63 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.env
E 65-65 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.env_self
E 67-68 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.env_nbr
D 73-73 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Adj
D 75-75 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Reach
D 77-77 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Preconn
D 79-79 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.adj_flip
D 83-83 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Adj.reach
D 85-85 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.reach_flip
D 87-89 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Adj.symm
D 91-91 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Reach.refl
D 93-93 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.reach_refl
D 95-96 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Reach.trans
D 98-104 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Reach.induct
D 106-107 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Reach.symm
D 109-112 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Reach.map
D 114-116 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Reach.const
D 118-126 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.induce
D 128-131 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.induce_flip_of_pos
D 133-136 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.induce_flip_of_neg
D 138-139 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Part
D 141-143 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.rename
D 145-146 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.rename_flip
D 148-149 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.rename_flip_apply
D 155-161 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Preconn.rename
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/MesoSpec.lean`

```text
D 27-27 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.port
D 29-30 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.env
D 34-37 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port
D 39-40 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.fast_port
D 42-46 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.easy_env_iff
D 48-50 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.self
D 52-54 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.nbr
D 56-58 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Fast.env
D 69-70 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoNames
D 71-72 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoShrink
D 73-74 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoSize
D 75-76 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoBudget
D 77-78 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoWidth
D 82-87 OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoScheme OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoScheme.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoScheme.codec OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoScheme.fast OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoScheme.key_easy OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoScheme.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoScheme.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoScheme.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoScheme.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoScheme.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoScheme.test_easy OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoScheme.toSepScheme
D 89-90 OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.scheme
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Near.lean`

```text
D 18-20 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Near
D 22-22 OAI.NumberTheory.Transcendence.Tensor.Diagonal.err
D 24-25 OAI.NumberTheory.Transcendence.Tensor.Diagonal.err_pos
D 27-27 OAI.NumberTheory.Transcendence.Tensor.Diagonal.err_nonneg
D 31-33 OAI.NumberTheory.Transcendence.Tensor.Diagonal.err_strictAnti
D 35-35 OAI.NumberTheory.Transcendence.Tensor.Diagonal.err_anti
D 37-40 OAI.NumberTheory.Transcendence.Tensor.Diagonal.two_pow_mul_err_add
D 42-46 OAI.NumberTheory.Transcendence.Tensor.Diagonal.mul_err_budget
D 52-53 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Near.of_abs
D 55-56 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Near.refl
D 58-59 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Near.mono
D 61-62 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Near.relax
D 70-76 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Near.trans
D 78-81 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Near.trans_budget
D 83-90 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Near.add
D 95-102 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Near.sum
D 104-107 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Near.sum_budget
D 109-114 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Near.diag
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCrossing.lean`

```text
D 33-34 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Label
D 36-37 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Table
D 39-48 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.e OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.t₁ OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.t₂ OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.t₃ OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.t₄ OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.u OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.v OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.width
D 50-53 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.contract
D 55-61 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.Small
D 67-78 OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingRule
D 80-81 OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.impossible OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.recOn
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCut.lean`

```text
D 28-34 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.dissociated_size
D 36-81 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.signed_family
D 85-117 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.spanned_of_decomp
D 126-127 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Noncrossing
D 129-131 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Allowed
D 135-157 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Allowed.split
D 159-160 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.interval
D 162-172 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.mem_interval
D 174-180 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.interval_append
D 182-222 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.thin_noncrossing
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchDecoder.lean`

```text
D 23-24 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Msg
D 26-27 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Bdy
D 31-31 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.send
D 32-32 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.encode
D 33-33 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.diag
D 35-37 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.send_inj
D 39-39 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.diag_inj
D 41-41 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.diag_swap
D 43-43 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Fits
D 45-47 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Fits.mono
D 49-49 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.fits_diag
D 50-50 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.fits_send
D 54-54 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.port
D 56-56 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.legs
D 58-69 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
D 73-80 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.box
D 82-105 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.good
D 107-114 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.small
D 116-143 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.eval
D 149-157 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Decoder
D 163-180 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Decoder.leaf
D 184-228 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Decoder.fork
D 230-257 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Decoder.finish
D 263-264 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.splice
D 266-269 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.splice_append
D 271-276 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.splice_comm
D 278-282 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Spanned
D 284-286 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Thin
D 290-297 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Thin.leaf
D 299-317 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Thin.fork
D 319-335 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.exists_digits
D 337-337 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.small
D 339-340 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.small.mono
D 342-342 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.term
D 344-364 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Thin.expand
D 366-386 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.spanned_of_small_family
D 388-390 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.card_bdy
D 392-411 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.thin_wide
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchFinish.lean`

```text
D 25-81 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.clip
D 85-110 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.edge_expansion
D 112-151 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Approx.exact_expansion
D 156-157 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Keeps
D 160-161 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.mask
D 163-169 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.mask_small
D 171-175 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.mask_id
D 177-177 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Legal
D 179-181 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.to_bdy
D 184-217 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.partition_mask
D 219-220 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.masked
D 222-225 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.Bounds.masked
D 233-262 OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assemblyStep
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchInitial.lean`

```text
D 20-20 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.hit
D 22-40 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.link
D 44-53 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.few_hits
D 55-82 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.links
D 86-90 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.leg_bound
D 92-153 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.initial
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchLocal.lean`

```text
D 24-29 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.finite OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.msg OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.state OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.wt
D 33-39 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.Small OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.Small.card OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.Small.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.Small.fst OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.Small.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.Small.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.Small.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.Small.snd OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.Small.wt
D 41-45 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.Small.mono
D 49-50 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.messages
D 52-58 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.card_states
D 60-64 OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.abs_prod_wt
D 70-72 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Matched OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Matched.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Matched.flip OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Matched.leg OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Matched.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Matched.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Matched.recOn
D 75-79 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.partition
D 82-87 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.partition_eq
D 89-103 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.abs_partition_le
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchNetwork.lean`

```text
D 21-23 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.graph OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.rule
D 25-25 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Signal
D 31-31 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.States
D 33-33 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.msg
D 35-35 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.weight
D 37-40 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Legal OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Legal.boundary OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Legal.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Legal.flip OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Legal.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Legal.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Legal.recOn
D 43-44 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.eval
D 46-50 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Good OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Good.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Good.disk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Good.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Good.nodup OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Good.preconn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Good.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Good.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Good.stub
D 54-54 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.left
D 55-55 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.right
D 57-59 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.left_inj
D 61-63 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.right_inj
D 65-68 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.first OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.second
D 77-78 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.legs
D 80-82 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.swap
E 84-85 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.swap_left
E 87-88 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.swap_right
D 90-93 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.darts
D 95-112 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.graft
D 114-115 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.flip_left
D 116-117 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.flip_right
D 119-127 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.left_mem
D 129-135 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.right_mem
D 137-164 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.matches_iff
D 166-182 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.preconn
D 184-191 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.area_subst
D 193-205 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.disk
D 207-226 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.good
D 228-231 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.small
D 233-234 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.split
E 236-236 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.msg_left
E 238-238 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.msg_right
D 240-245 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.weight_eq
D 247-268 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.legal_iff
D 270-295 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.Joint.eval_graft
D 303-304 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.rename
D 306-313 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.good_rename
D 315-348 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.eval_rename
D 350-360 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.eval_ofFn
D 362-374 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Network.to_piece
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchPolygon.lean`

```text
D 25-25 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Slice
D 27-31 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Space OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Space.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Space.el OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Space.finite OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Space.mix OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Space.mix_mix OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Space.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Space.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Space.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Space.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Space.recOn
D 35-38 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Space.prod
D 40-43 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Space.atom
D 45-48 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Space.family
D 52-53 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Preserves
D 55-56 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Local
D 58-59 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.SeparableAt
D 61-61 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Separable
D 63-64 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Local.post
D 66-68 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Local.pull
D 70-72 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Local.pair
D 74-75 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Local.separable
D 77-79 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Separable.mul
D 81-83 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Separable.pull
D 85-90 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge.ext OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge.ext_iff OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge.le OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge.lt OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge.src OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge.tgt
D 94-95 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge.code
D 97-99 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge.inj
D 101-101 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.instFintypeEdge
D 103-104 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.card_edge
D 106-106 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge.cuts
D 108-113 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Strand OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Strand.a OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Strand.b OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Strand.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Strand.d OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Strand.la OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Strand.lb OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Strand.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Strand.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Strand.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Strand.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Strand.recOn
D 117-117 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Strand.Ok
D 119-120 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.pack
D 122-125 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Strand.combine
D 127-136 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Strand.split
D 138-140 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.strand
D 145-145 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.d
D 147-147 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.Ok
D 149-149 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.cost
D 151-152 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.pull
D 154-155 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.ok_pull
E 157-158 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.cost_pull
D 160-163 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.zero
D 165-168 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.change_strand
D 170-196 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.change_effect
D 198-203 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.add
D 205-214 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.split
D 216-218 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.Tag
D 223-230 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.card_tag
D 232-233 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.tag
D 237-255 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.rect
D 257-259 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.Fat
D 263-265 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.inc
D 267-267 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.band
D 269-271 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.potential
D 273-298 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.thin_cut_bound
D 300-301 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.potential_le
D 303-315 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.energy_le
D 317-317 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.terminal
D 319-319 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Joint
D 321-326 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.g OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.sep OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.web OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Ω
D 328-338 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.SeparableAt.trace
D 341-353 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.SeparableAt.mask
D 360-361 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.eval
D 363-366 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Small OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Small.card OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Small.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Small.load OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Small.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Small.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Small.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Small.weight
D 368-368 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.energy
D 372-382 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Small.sum_bound
D 384-387 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Small.eval_bound
D 389-422 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Small.interval_span
D 424-432 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Small.thin
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchSpec.lean`

```text
D 30-41 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.G OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.disk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.e OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.fixed OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.inj OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.leg OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.n OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.preconn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.rule OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.size
D 47-49 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.eval
D 51-55 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.Bounds OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.Bounds.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.Bounds.lower OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.Bounds.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.Bounds.narrow OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.Bounds.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.Bounds.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.Bounds.upper OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Piece.Bounds.wide
D 59-71 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.CanExpand
D 75-78 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchRule
D 80-82 OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchStraighten.lean`

```text
D 24-24 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Below
D 25-25 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Above
D 30-31 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Below.mono
D 33-33 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Below.zero
D 34-35 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Below.pow
D 37-39 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Below.int
D 41-41 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Below.neg
D 43-45 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Below.add
D 47-47 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Below.sub
D 49-51 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Below.mul
D 53-60 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Below.sum
D 62-62 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Above.zero
D 63-63 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Above.pow
D 64-64 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Above.int
D 66-71 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Above.mono
D 73-76 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Above.add
D 78-81 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Above.sub
D 83-87 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Above.mul
D 89-92 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Above.sum
D 94-101 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.strip
D 105-106 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Almost
D 111-112 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Almost.refl
D 118-124 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Almost.trans
D 126-132 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Almost.scale
D 134-140 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Almost.sum
D 146-149 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.tendsto_div_const
D 151-172 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.eventually_exp
D 174-179 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.div_lower
D 187-191 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Approx
D 195-201 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Approx.of_thin
D 203-230 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Approx.combine
D 232-257 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.approx
D 259-312 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.depth_lemma
D 314-331 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.straighten
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchUncross.lean`

```text
D 25-34 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.a OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.ab OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.b OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.bc OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.bound OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.c OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.cd OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.d OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.recOn
D 41-42 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.e13
D 43-44 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.e24
D 46-47 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.e12
D 48-49 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.e34
D 50-51 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.e23
D 52-53 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.e14
D 55-55 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.cross
D 56-56 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.horiz
D 57-57 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.vert
D 59-62 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.horiz_inc
D 64-67 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.vert_inc
D 69-72 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.potential_cast
D 74-80 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.horiz_potential
D 82-87 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.vert_potential
D 89-102 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.drop
D 110-110 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.All
D 112-124 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.a OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.b OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.c OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.core OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.cost OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.d OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.la OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.lb OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.lc OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.ld OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.ok OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.q OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.recOn
D 126-140 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.spot
D 152-152 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.kernel
D 154-155 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.test
D 157-164 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.eval_test
D 166-167 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.resolved
D 173-173 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.Color
D 174-174 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.Tuple
D 176-179 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.aux
D 181-184 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.linked
D 186-190 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.weight
D 193-209 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.contract
D 211-214 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.aux_card
D 216-223 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.weight_bound
D 227-227 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.AuxΩ
D 228-228 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.New
D 230-230 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.fst
D 231-231 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.snd
D 233-233 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.proj
D 235-240 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.aux_local
D 242-243 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.newKernel
D 245-252 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.sep
D 254-271 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.new_web
D 273-312 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.child
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseA.lean`

```text
D 35-35 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.p
D 36-36 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.z
D 38-39 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.arity_pos
D 41-42 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.arity_bound
D 44-47 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.total
D 49-56 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.calls
D 58-59 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.Comp
D 63-66 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.bus
D 68-73 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.small
D 75-79 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.bounded
D 81-82 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.Works
D 84-91 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.sum_host
D 93-100 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.near
D 102-111 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.ask_easy
D 113-115 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.ask_sum
D 117-123 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.host_slab
D 125-134 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.final
D 138-139 OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseABus.lean`

```text
D 42-42 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.headerLen
D 44-45 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.arity
D 47-48 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.headerBit
D 50-51 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.early
D 53-54 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cable
D 56-58 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask
D 60-62 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_early
D 64-66 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_cable
D 68-72 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.terminal_cases
D 74-82 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_inj
D 84-85 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Call
D 87-88 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.header
D 90-92 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.invoke
D 94-95 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.query
D 97-97 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.origin
D 99-104 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.query_inj
D 106-107 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shift
D 109-109 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shift_nonpos
D 113-117 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.D OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.finite OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.gate OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.kit OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.recOn
D 127-127 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Record
D 129-129 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.root
D 131-132 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.marked
D 134-135 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.marked_iff
D 137-138 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.bonus
D 140-141 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.offset
D 143-144 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Preamble
D 146-147 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Slot
D 149-150 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Fits
D 152-153 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Internal
D 155-157 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Bridge
D 159-159 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.forget
D 161-165 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Linked
D 167-176 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.loom
D 180-181 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Deal
D 185-186 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.records
D 188-189 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.cost
D 191-192 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Accepted
D 194-195 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.exponent
D 197-200 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Bounded
D 202-204 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.mmap_sum
D 206-211 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.filter_sum
D 213-220 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.records_rows
D 222-240 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.records_inj
D 242-245 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.card_marked
D 247-255 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.marks
D 257-264 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.sum_bonus
D 266-267 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.inputs
D 269-272 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.sum_cost
D 274-279 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.sum_exp
D 281-285 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.accepted_iff
D 287-292 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.checks_iff
D 299-304 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Correct OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Correct.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Correct.extract OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Correct.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Correct.neat OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Correct.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Correct.recOn
D 306-309 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.regular
D 311-315 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.valid_iff
D 317-322 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.records_term
D 324-348 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.loom_val
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoom.lean`

```text
D 36-36 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.loomCap
D 38-51 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.D OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.R OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.charge OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.exp OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.finite OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.finiteD OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.label OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.mark OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.test OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.weight OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.weight_bound
D 59-60 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Woven
D 62-64 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Weavable
D 66-67 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Inputs
D 69-74 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Checks OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Checks.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Checks.charges OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Checks.hi OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Checks.inputs OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Checks.lo OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Checks.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Checks.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Checks.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Checks.size
D 76-77 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Valid OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Valid.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Valid.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Valid.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Valid.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Valid.toChecks OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Valid.weavable
D 79-79 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Config
D 84-85 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.term
D 87-87 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.val
D 89-94 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Neat OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Neat.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Neat.inj OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Neat.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Neat.preconn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Neat.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Neat.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Neat.sparse OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Neat.unique OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Neat.woven
D 96-99 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Regular
D 106-108 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.name OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.sep
D 114-114 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.Alphabet
D 116-116 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.Color
D 118-120 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.good
D 122-122 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.Row
D 124-124 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.base
D 126-127 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.key
D 129-129 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.sock
D 132-132 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Receipt
D 134-136 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.ticket
D 138-139 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.money
D 145-156 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.soup
D 162-170 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.sum_money
D 172-179 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.sum_ticket
D 181-195 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.money_le_iff
D 201-210 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.soup_charges
D 212-215 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.soup_exponent
D 217-220 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.soup_term
D 222-241 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.soup_valid_iff
D 245-245 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.label
D 247-248 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.Certified
D 252-261 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.of_match
D 265-270 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.flatten_valid
D 272-273 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.flatten
D 275-300 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.lift_neat
D 304-311 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.bijective_flatten
D 313-317 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.soup_val
D 323-329 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.sum_key_load_le
D 331-346 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.money_sparse
D 352-398 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.sparsity_le
D 402-422 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.sparse_result
D 424-427 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.CutParams.smallA
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean`

```text
D 33-39 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.charge OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.dim OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.limit OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.rows OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.slope
D 47-48 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.recordCodec
E 52-52 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseALoomHost___macroRules__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseALoomHost_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Bus_Small_termW_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.termW
E 53-53 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseALoomHost___macroRules__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseALoomHost_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Bus_Small_termK_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.termK
E 54-54 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseALoomHost___macroRules__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseALoomHost_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Bus_Small_termQ_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.termQ
E 55-55 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseALoomHost___macroRules__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseALoomHost_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Bus_Small_termR_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.termR
E 56-56 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseALoomHost___macroRules__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseALoomHost_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Bus_Small_termZ_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.termZ
D 58-60 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.tile_len
D 62-63 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.narrow
D 67-75 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.preamble
D 77-97 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.link
D 99-104 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.test
D 106-107 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.pin_bound
D 109-114 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.step_bound
D 116-120 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.offset_bound
D 122-126 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.charge_tile
D 128-137 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.exp_bound
D 139-147 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.charge_bound
D 149-186 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.fast
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseASpeed.lean`

```text
D 26-26 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.loomBudget
E 32-32 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseASpeed___macroRules__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseASpeed_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Loom_termW_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.termW
E 33-33 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseASpeed___macroRules__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseASpeed_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Loom_termK_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.termK
E 34-34 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseASpeed___macroRules__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseASpeed_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Loom_termCap_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.termCap
D 36-46 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Fast OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Fast.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Fast.charge OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Fast.charge_small OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Fast.dim OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Fast.exp OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Fast.exp_small OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Fast.label OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Fast.mark OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Fast.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Fast.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Fast.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Fast.row_fast OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Fast.test OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.Fast.weight
E 50-50 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseASpeed___macroRules__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseASpeed_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Loom_termReceipt_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.termReceipt
E 51-51 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseASpeed___macroRules__private_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseASpeed_0_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Loom_termNames_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom._aux_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PhaseASpeed___unexpand_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_fin_1 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.termNames
D 53-68 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.row_fast
D 70-81 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.ticket_easy
D 83-88 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.tiny_fast
D 90-136 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.fastA
D 138-144 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.exists_soup
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseAWeave.lean`

```text
D 26-29 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.linked
D 31-41 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Linked.slot
D 45-51 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.G OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.V OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.f OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.finite OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.inputs OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.woven
D 59-59 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.Local
D 60-60 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.head
D 61-61 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.tile
D 62-62 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.inner
D 63-63 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.terminal
D 65-81 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.inner_flip
D 83-85 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.inner_match
D 87-87 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.Rooted
D 89-108 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.rooted
D 110-113 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.roots
D 115-117 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.panel
D 119-119 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.pin
D 121-127 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.head_eq
D 129-130 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.line
D 132-148 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.pair
D 150-151 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.call
D 153-156 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.head_call
D 158-166 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.valid
D 168-168 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.deal
D 170-180 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.deal_records
D 184-188 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.extract
D 194-200 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.G OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.V OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.finite OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.fits OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.tab OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.tile
D 206-209 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.exists_run
D 215-216 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.f
D 218-221 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.tab_f
D 223-227 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.inj
D 229-230 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.panel
D 232-232 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.map
D 234-238 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.bit
D 240-242 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.preamble
D 244-244 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.plug
D 246-246 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.stub
D 248-250 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.slot
D 252-255 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.eq_stub
D 257-259 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.bit_stub
D 261-275 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.link_forward
D 277-291 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.link_back
D 293-295 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.woven
D 297-304 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.unique
D 306-311 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.neat
D 315-319 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.correct
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBOutput.lean`

```text
D 38-42 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.total_at
D 44-47 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.total_mix
D 53-54 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.post
D 56-57 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.unitCharge
D 59-59 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.fee
D 61-61 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.score
D 63-64 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.mix
D 66-66 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.aggregate
D 70-74 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.total_post
D 76-80 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.total_unit
D 82-88 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.total_fee
D 90-95 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.total_blend
D 99-101 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.colorFinite
D 103-103 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.Small
D 104-104 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.Coord
D 106-107 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.tax
D 109-110 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.offset
D 112-112 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.perKey
D 114-115 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.perWorker
D 117-140 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.output
D 142-144 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.small
D 146-148 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.ChargesOK
D 150-161 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.charges_iff
D 163-169 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.total_worker
D 171-181 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.roots_fiber
D 183-189 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.localize
D 193-201 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.worker_checks
D 203-212 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.key_job
D 214-220 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.key_checks
D 222-227 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.tax_checks
D 229-234 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.aggregate_charges
D 236-238 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.aggregate_size
D 240-242 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.aggregate_exponent
D 244-254 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.aggregate_valid
D 256-262 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.aggregate_term
D 264-272 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.value_eq
D 284-284 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.w
D 285-285 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.budget
D 287-288 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.rawCodec
D 290-290 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.rowCodec
D 292-292 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.workerCodec
D 294-296 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.localCodec
D 298-300 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.coordCodec
D 302-307 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.short
D 309-315 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.short_sigma
D 317-318 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.tile_fast
D 320-321 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.tile_len
D 323-326 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.small_card
D 328-330 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.query_card
D 332-332 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.widen
D 334-347 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.coord_fast
D 349-353 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.threshold_easy
D 355-360 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.row_fast
D 362-363 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.key_easy
D 365-366 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.packet_easy
D 368-369 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.tile_easy
D 371-373 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.anchor_easy
D 375-377 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.any_tile
D 379-381 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.any_amount
D 385-388 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.post_emits
D 390-406 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.mix_fast
D 408-422 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.tax_emits
D 426-431 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.key_emits
D 433-447 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.ballot_emits
D 449-455 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.token_emits
D 457-461 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.check_emits
D 463-469 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.worker_emits
D 471-474 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.charge_emits
D 478-486 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.once_emits
D 488-512 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.ext_emits
D 514-530 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.fast
D 534-543 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.assemblyStep
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBProfile.lean`

```text
D 51-53 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Sparse.summary
D 57-58 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Sparse.Sorted
D 64-70 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Sparse.Sorted.read
D 72-83 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Sparse.Sorted.index
D 85-86 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Sparse.Sorted.load_eq
D 88-94 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Sparse.Sorted.unique
D 98-116 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Sparse.exists_sorted
D 124-125 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.width
D 126-127 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel
D 129-131 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.data OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.small OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.toSoup
D 133-134 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.block
D 135-136 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.packetLimit
D 137-138 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel
D 139-140 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.quota
D 142-142 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Index
D 143-143 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Slots
D 145-146 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Extra
D 148-151 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.extra
D 153-155 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.once
D 157-162 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.sum_once
D 168-168 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Public
D 170-171 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.publicRow
D 173-174 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.offsets
D 176-177 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.publicExt
D 179-180 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.publicThreshold
D 182-182 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.hot
D 184-186 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Admits
D 188-188 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.publicSum
D 190-204 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.publicSum_eq
D 206-213 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.admits_iff
D 215-220 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.valid_iff
D 222-225 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.load_publicSum
D 227-242 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.public_bounds
D 244-257 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.grouped_bound
D 261-261 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Packet
D 262-262 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Job
D 263-263 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Profile
D 265-265 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.summary
D 266-266 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.net
D 267-267 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.temperature
D 269-272 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Allowed OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Allowed.admits OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Allowed.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Allowed.distinct OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Allowed.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Allowed.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Allowed.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Allowed.volume
D 274-276 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.temperature_le
D 278-279 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.publicCodec
D 281-282 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.packetCodec
D 291-291 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Vec
D 293-295 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Sorted
D 297-299 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Ordered
D 301-302 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Pure
D 304-306 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Pass
D 308-308 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.State
D 310-310 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.emit
D 312-315 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.sorted_load
D 317-320 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.load_emit
D 322-330 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.sorted_unique
D 332-337 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.emit_ne
D 339-351 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.faithful
D 353-368 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.localize
D 370-373 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.public_aggregate
D 375-389 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.aggregate_valid
D 393-394 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.factor
D 396-399 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.exponent_aggregate
D 401-409 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.weights_sum
D 411-425 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.val_eq
D 431-432 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.tape
D 433-434 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.recutIndex
D 435-436 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.volume
D 440-441 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.terminals
D 443-444 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.terminals_pos
D 446-446 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Terminals
D 448-450 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.terminal
D 456-460 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.sum_terminals
D 462-463 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.public_fast
D 465-466 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.packet_fast
D 468-469 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.pair_fast
D 471-474 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.word
D 476-479 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.word_easy
D 481-483 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.bits
D 485-487 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.bits_terminal
D 489-494 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.bits_inj
D 496-500 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.card_le
D 502-507 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.profile_card
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBRows.lean`

```text
D 36-37 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.first
D 43-43 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Worker
D 44-44 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.worker
D 46-46 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.blank
D 54-54 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.Tile
D 55-55 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.Color
D 57-57 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.tileBit
D 59-60 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.label
D 62-62 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.slot
D 64-64 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.position
D 66-72 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.slot_position
D 74-74 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.Anchor
D 76-77 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.Raw
D 78-78 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.Allowed
D 80-80 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.Row
D 82-82 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.key
D 83-83 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.tile
D 84-84 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.packet
D 85-85 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.tag
D 87-89 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.decorate
D 91-92 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.emit
D 94-98 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.emit_tagged
D 100-104 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.emit_ne
D 106-108 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.tile_inj
D 110-133 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.faithful
D 139-145 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.each
D 147-170 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.position_sum
D 172-184 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.anchor_sum
D 194-194 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.Query
D 195-195 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.Token
D 197-197 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.addressEmb
D 199-199 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.address
D 201-201 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.vote
D 203-205 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.ballot
D 207-208 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.token
D 210-235 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.token_jobs
D 237-238 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.TokensPass
D 240-256 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.tokens_iff
D 260-261 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.tint
D 263-264 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.socket
D 266-267 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.root
D 269-270 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.root_nonneg
D 272-272 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.roots
D 274-274 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.Balanced
D 278-287 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.bal_iff
D 289-298 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.roots_eq
D 300-304 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.balanced_emit
D 306-310 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.roots_emit
D 314-314 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.Local
D 316-317 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.check
D 319-320 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.Good
D 322-327 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.good_iff
D 329-330 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.good_emit
D 332-368 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.decode
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBSlabs.lean`

```text
D 27-27 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Field
D 28-28 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Guess
D 32-33 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.codec
D 35-35 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.job
D 37-38 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.lab
D 40-41 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.wt
D 43-44 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.slots_card
D 46-50 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.codec_fast
D 52-54 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.guess_key
D 56-58 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.guess_packet
D 60-62 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.guess_row
D 64-67 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.lab_easy
D 71-82 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.test_sorted
D 84-90 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.test_ordered
D 92-107 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.test_pure
D 115-130 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.emissions_row
D 132-138 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.emissions_guessed
D 140-144 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.posting
D 146-152 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.emissions_summary
D 154-161 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.test_pass
D 165-179 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.wt_easy
D 181-191 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.wt_bound
D 193-199 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.sum_mask
D 201-215 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.compiled_sum
D 217-225 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.slabs
D 231-234 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.C OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.S OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.spec
D 238-244 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.obtain_stage
D 248-248 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.kit
D 249-249 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.gate
D 251-253 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.bundle
D 255-256 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.value
D 258-265 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.bundle_near
D 267-274 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.value_near
D 278-278 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.State
D 280-281 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.cost
D 283-284 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.Accept
D 286-287 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.exponent
D 289-291 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.term
D 293-297 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.bounds
D 299-304 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.bundle_eq
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Scale.lean`

```text
D 26-27 OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak
D 29-30 OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap
D 32-33 OAI.NumberTheory.Transcendence.Tensor.Diagonal.horizon
D 35-42 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B_eq OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T_large OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T_small OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.far OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.far_large OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recOn
D 48-48 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.n
D 49-49 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L
D 50-50 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N
D 51-51 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid
D 52-52 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input
D 53-53 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D
D 55-69 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.exists_large
D 71-72 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.horizon_lt_T
D 74-74 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T_pos
D 76-76 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B_zero
D 78-78 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B_one
D 80-80 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B_pos
D 83-84 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B_add
D 86-87 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B_mul
D 89-92 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B_strictMono
D 94-94 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B_mono
D 96-96 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L_pos
D 98-98 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.n_pos
D 100-100 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N_pos
D 102-109 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B_far_lt_N
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorBlock.lean`

```text
D 32-35 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.mask
D 37-46 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.masked
D 50-56 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.fiberRoot
D 61-63 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.Checks
D 65-67 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.onFiber
D 69-72 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.checks_iff
D 76-96 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.chk
D 98-105 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.total
D 109-113 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.System OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.System.bound OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.System.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.System.check OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.System.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.System.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.System.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.System.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.System.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.System.weight
D 117-118 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.pay
D 120-122 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.tot
D 124-125 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.Solution
D 127-127 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.Label
D 129-134 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.Test
D 136-137 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.Valid
D 141-149 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.Valid.agree
D 151-153 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.Valid.chk
D 157-180 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.Valid.solution
D 184-200 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Block.compile
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorConstruction.lean`

```text
D 11-11 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Label
D 15-19 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Test
D 21-21 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.key
D 25-26 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Valid
D 30-67 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.certificate
D 69-81 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.scheme
D 83-88 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.card
D 93-100 OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assemblyStep
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorDecision.lean`

```text
D 25-25 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Trial
D 29-31 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Hit
D 36-36 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.below
D 38-41 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.below_plus
D 43-45 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.below_lt
D 47-63 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.window
D 65-83 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.hit
D 85-85 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.quantile
D 87-90 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.hit_iff
D 92-111 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.heavy_quantile
D 115-117 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Pick
D 119-128 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.pick
D 130-131 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Before
D 133-138 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.before_wf
D 142-142 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.targets
D 144-146 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Ok
D 148-149 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Rule
D 151-173 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.rule
D 175-184 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.targeted
D 188-192 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Rule.ok
D 194-203 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Rule.no
D 205-208 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Rule.light
D 210-223 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Rule.step
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorFast.lean`

```text
D 23-23 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.port
D 25-28 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Info OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Info.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Info.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Info.nbr OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Info.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Info.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Info.self OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Info.side
D 30-31 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.ports
D 33-34 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.trials
D 36-37 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.stats
D 39-40 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.four
D 42-43 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.label
D 45-47 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.sumRow
D 49-51 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.header
D 53-54 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.round
D 56-57 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.roundInput
D 59-61 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.alphabet
D 63-63 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.input
D 67-80 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.recognize
D 82-85 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.add4
D 89-90 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.port_const
D 92-109 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.parentTest
D 111-126 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.sumTest
D 128-136 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.mask
D 140-142 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.load
D 144-157 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.counts
D 159-170 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.weight
D 172-181 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.hit
D 183-198 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.check
D 200-224 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.roundTest
D 228-241 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.test
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorGraded.lean`

```text
D 20-24 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.big OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.fuel OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.pow OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.w
D 26-29 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Source OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Source.b OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Source.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Source.inputs OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Source.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Source.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Source.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Source.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Source.recOn
D 33-34 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Recognize OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Recognize.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Recognize.fast OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Recognize.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Recognize.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Recognize.recOn
D 36-38 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Access OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Access.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Access.easy OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Access.len OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Access.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Access.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Access.recOn
D 40-41 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Query OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Query.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Query.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Query.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Query.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Query.test
D 43-45 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Amount OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Amount.bound OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Amount.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Amount.digits OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Amount.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Amount.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Amount.recOn
D 50-51 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.pow'
D 53-55 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.jump
D 57-58 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.mono
D 60-60 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.base
D 62-62 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.left
D 63-63 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.right
D 65-71 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.add_two
D 73-81 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.add_three
D 83-85 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.square
D 87-90 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.repeat_cost
D 92-94 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Budget.repeats
D 103-104 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Recognize.mono
D 106-108 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Recognize.prod
D 110-112 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Recognize.array
D 120-120 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Query.const
D 122-123 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Query.mono
D 125-126 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Query.congr
D 128-129 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Query.not
D 131-133 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Query.and
D 135-137 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Query.or
D 139-141 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Query.imp
D 145-147 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Query.all
D 149-151 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Query.ex
D 158-159 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Access.mono
D 161-165 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Access.prod
D 167-169 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Access.fst
D 171-173 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Access.snd
D 175-179 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Access.get
D 181-188 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Access.eq
D 190-195 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Access.eq_const
D 197-199 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Access.ite
D 206-208 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Amount.const
D 210-211 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Amount.tiny
D 213-215 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Amount.mono
D 217-224 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Amount.ite
D 228-242 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.add OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.eq OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.fin OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.le OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.lt OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.scale OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.val
D 246-248 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Access.val
D 253-255 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Amount.scale
D 257-259 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Amount.add
D 261-263 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Amount.lt
D 265-267 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Amount.le
D 269-271 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Amount.eq
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorMeso.lean`

```text
D 25-43 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.cheap
D 47-47 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base
D 49-56 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.budget
D 59-61 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.fuel_low
D 63-63 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q
D 64-64 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth
D 66-77 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.meso
D 81-81 OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assemblyStep
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorNumeric.lean`

```text
D 14-23 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.cost
D 25-26 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Amount.nd
D 28-58 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assemblyStep
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorProgress.lean`

```text
D 38-40 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Led OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Led.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Led.leader OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Led.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Led.part OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Led.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Led.recOn
D 42-46 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Led.base
D 48-59 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.flood
D 63-63 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.vol
D 65-66 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.wt
D 70-71 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.vol_card
D 73-78 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.wt_symm
D 80-84 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.dart_of_pos
D 88-88 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.degree
D 90-90 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.load
D 92-96 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Step OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Step.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Step.heavy OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Step.idem OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Step.light OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Step.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Step.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Step.recOn
D 100-103 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Step.dart
D 105-136 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Step.led
D 138-156 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.hist
D 158-162 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.degree_eq
D 164-171 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.degree_le
D 173-179 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.sum_degree
D 181-188 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.sum_load
D 190-198 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.load_singleton
D 200-216 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.degree_coarsen
D 218-229 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.load_coarsen_le
D 231-249 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Step.load_le
D 252-262 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.layer
D 264-298 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Step.centers
D 300-306 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.cross_coarsen
D 308-318 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Step.cross_le
D 320-355 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Step.progress
D 359-387 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.decay
D 389-431 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.iterates
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorRound.lean`

```text
D 21-22 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.Header
D 24-24 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.volOf
D 25-25 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.degOf
D 26-26 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.targetsOf
D 27-27 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.loadOf
D 29-31 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.DartStat
D 33-34 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.Stat
D 36-36 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.less
D 37-37 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.mass
D 38-38 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.eligible
D 40-46 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.counts
D 49-52 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.weight
D 54-58 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.Check
D 60-68 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.system
D 73-73 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.total
E 75-75 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.totalVol
D 78-87 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.census
D 89-90 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.totalDeg
D 92-96 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.totalLess
D 98-102 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.totalMass
D 104-116 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.totalElig
D 118-138 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.solution_iff
D 140-154 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.solved
D 158-158 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.sums
D 159-159 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.Label
D 161-161 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.merge
D 163-163 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.Test
D 167-168 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.Valid
D 172-174 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.valid
D 176-179 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.step
D 181-182 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.stat_card
D 184-184 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.expn
D 186-201 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Round.card
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorSpec.lean`

```text
D 33-35 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.arcs
D 37-40 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
D 42-44 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Sparse
D 46-47 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.cross
D 49-65 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.card_range_le_cross_add_one
D 69-74 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Cut OAI.NumberTheory.Transcendence.Tensor.Diagonal.Cut.bound OAI.NumberTheory.Transcendence.Tensor.Diagonal.Cut.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Cut.leader OAI.NumberTheory.Transcendence.Tensor.Diagonal.Cut.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Cut.part OAI.NumberTheory.Transcendence.Tensor.Diagonal.Cut.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Cut.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Cut.small
D 76-85 OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme.alphabet OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme.cut OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme.finite OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme.key OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme.test OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme.valid
D 90-93 OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.scheme
D 97-112 OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme.alphabet OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme.card OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme.finite OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme.name OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme.rooted OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme.sound OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme.test OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme.valid
D 116-131 OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme.alphabet OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme.card OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme.finite OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme.sound OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme.test OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme.total OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme.valid
D 135-137 OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.names OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.sums
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorTree.lean`

```text
D 22-37 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.triangular
D 43-44 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Label
D 46-46 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.depth
D 48-52 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Test
D 54-55 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Valid
D 59-61 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Path OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Path.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Path.nil OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Path.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Path.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Path.step
D 63-68 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Valid.root_iff
D 70-78 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Valid.path
D 80-86 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Path.reached
D 88-93 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Valid.preconn
D 95-101 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Valid.depth_le
D 103-113 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Valid.le
D 115-116 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Valid.unique
D 118-167 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.exists_valid
D 169-170 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.sends
D 172-173 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.child
D 175-175 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild
D 177-178 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.child_flip
D 180-185 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Valid.send_lt
D 187-189 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Valid.child_lt
D 191-203 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Valid.topDown
D 205-206 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.subpay
D 208-209 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Totals
D 213-228 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.totals
D 230-252 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Totals.root_val
D 254-260 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Totals.child_le
D 262-266 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Totals.bound
D 270-271 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.start
D 273-275 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Prefix
D 277-292 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.prefix_exists
D 296-301 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Prefix.unique
D 303-315 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.four
D 317-337 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Prefix.window
D 339-363 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Prefix.numbering
D 367-367 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Row
D 369-378 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.row_card
D 382-383 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.read
D 385-386 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.Check
D 388-391 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.CountCheck
D 393-397 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.NameCheck
D 399-403 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.checked
D 405-408 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.checkedPrefix
D 410-419 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.count
D 421-447 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.sumScheme
D 449-490 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.nameScheme
D 495-496 OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assemblyStep
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SocketCharge.lean`

```text
D 21-22 OAI.NumberTheory.Transcendence.Tensor.Diagonal.pulse
D 24-26 OAI.NumberTheory.Transcendence.Tensor.Diagonal.socketCharge
D 28-30 OAI.NumberTheory.Transcendence.Tensor.Diagonal.pulse_swap
D 32-42 OAI.NumberTheory.Transcendence.Tensor.Diagonal.sum_pulse
D 44-48 OAI.NumberTheory.Transcendence.Tensor.Diagonal.sum_socketCharge
D 50-54 OAI.NumberTheory.Transcendence.Tensor.Diagonal.socketCharge_le_iff
D 58-63 OAI.NumberTheory.Transcendence.Tensor.Diagonal.emits_pulse
D 65-68 OAI.NumberTheory.Transcendence.Tensor.Diagonal.emits_socketCharge
D 72-78 OAI.NumberTheory.Transcendence.Tensor.Diagonal.sum_filter_post
D 80-91 OAI.NumberTheory.Transcendence.Tensor.Diagonal.sum_zero_of_flip
D 95-96 OAI.NumberTheory.Transcendence.Tensor.Diagonal.load_pulse
D 98-142 OAI.NumberTheory.Transcendence.Tensor.Diagonal.socketCharge_sparse
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Soup.lean`

```text
D 33-49 Multiset.encoderOfCardBound
D 53-54 Multiset.finite_of_cardBound
D 56-61 Multiset.card_of_cardBound
D 67-87 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Coord OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Key OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Row OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.cap OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.charge OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.coord_fin OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.coord_ne OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.exp OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.extCharge OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.key OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.key_fin OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.row_fin OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.threshold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.weight OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.weight_bound
D 95-96 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.charges
D 97-97 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.exponent
D 98-98 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.weights
D 100-104 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Valid OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Valid.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Valid.charges OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Valid.hi OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Valid.lo OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Valid.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Valid.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Valid.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Valid.size
D 106-106 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Config
D 108-109 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig
D 111-112 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.term
D 114-114 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.val
D 116-118 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.pinCounts
D 121-122 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.group
D 125-131 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.sparsity
D 133-136 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.SmallA OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.SmallA.cap OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.SmallA.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.SmallA.group OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.SmallA.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.SmallA.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.SmallA.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.SmallA.sparse
D 138-139 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.SmallB
D 141-157 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.val_by_pin
D 165-165 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Pin
D 167-167 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Cables
D 169-171 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor
D 173-176 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor_neighbor
D 178-180 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Paired
D 182-182 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Wiring
D 186-187 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
D 193-194 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.pinCounts
D 196-197 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.val
D 199-210 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.val_eq_one_add
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SoupCalculus.lean`

```text
D 33-43 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.pull
D 45-50 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.comp
D 52-57 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.padLE
D 59-90 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.by_cases
D 92-97 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.ite
D 99-113 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.neg
D 115-118 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.bound_two
D 120-120 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.evalCost
D 122-132 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.eval
D 134-134 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.zeroCost
D 136-150 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.test_zero
D 158-162 OAI.NumberTheory.Transcendence.Tensor.Diagonal.get_present
D 164-165 OAI.NumberTheory.Transcendence.Tensor.Diagonal.isSome_test
D 167-177 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Digits.optionElim
D 179-189 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.optionElim
D 191-201 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy.optionMap
D 203-219 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit.sumElim
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SoupFast.lean`

```text
D 34-36 OAI.NumberTheory.Transcendence.Tensor.Diagonal.postAt
D 38-39 OAI.NumberTheory.Transcendence.Tensor.Diagonal.postAt_apply
D 41-42 OAI.NumberTheory.Transcendence.Tensor.Diagonal.postAt_zero
D 44-45 OAI.NumberTheory.Transcendence.Tensor.Diagonal.load
D 51-63 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.amount OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.amount_easy OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.dst OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.dst_easy OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.small OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.spec
D 65-69 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits
D 77-79 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.inputCodec
D 81-95 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.casesOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.charge_emits OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.coord OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.coord_fast OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.exp_easy OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.exp_small OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.ext_emits OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.key OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.key_easy OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.key_fast OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.mk OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.noConfusion OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.rec OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.recOn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.row OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.row_fast OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.threshold_easy OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.weight_easy
D 97-97 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.Fast
D 99-99 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastA
D 101-101 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastB
D 105-114 OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseB
D 128-130 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.emits
D 132-136 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.apply
D 138-142 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.hit
D 144-152 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.mono
D 154-161 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.idle
D 163-180 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.add
D 182-190 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emissions.reindex
D 196-199 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.congr
D 201-204 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.mono
D 206-212 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.widen
D 222-233 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.after
D 235-242 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.pad
D 244-252 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.zero
D 254-259 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.add
D 261-272 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.single
D 274-282 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.finset_sum
D 284-287 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.sum
D 289-303 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.dense
D 307-332 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.embed
D 334-345 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.inl
D 347-358 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.inr
D 360-365 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.sumElim
D 367-377 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.tag
D 389-396 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.support_bound
D 398-408 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.bound
D 417-421 OAI.NumberTheory.Transcendence.Tensor.Diagonal.load_eq_sum
D 425-426 OAI.NumberTheory.Transcendence.Tensor.Diagonal.load_le_card
D 428-430 OAI.NumberTheory.Transcendence.Tensor.Diagonal.load_pos_iff
D 432-434 OAI.NumberTheory.Transcendence.Tensor.Diagonal.load_zero
D 449-454 OAI.NumberTheory.Transcendence.Tensor.Diagonal.load_add_le
D 456-462 OAI.NumberTheory.Transcendence.Tensor.Diagonal.load_finset_sum_le
D 464-469 OAI.NumberTheory.Transcendence.Tensor.Diagonal.load_postAt_le
D 471-477 OAI.NumberTheory.Transcendence.Tensor.Diagonal.load_multiset_sum_le
D 479-484 OAI.NumberTheory.Transcendence.Tensor.Diagonal.load_sum_elim
D 510-517 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.load_charges
D 519-526 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.charges_bound
D 528-535 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData.exponent_bound
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Dual/Separation.lean`

```text
D 35-53 OAI.NumberTheory.Transcendence.Tensor.Dual.coeff_mem
D 55-104 OAI.NumberTheory.Transcendence.Tensor.Dual.annihilate_integral
D 106-140 OAI.NumberTheory.Transcendence.Tensor.Dual.annihilate_atom
D 145-148 OAI.NumberTheory.Transcendence.Tensor.Dual.points_zero
D 150-163 OAI.NumberTheory.Transcendence.Tensor.Dual.points_retract
D 165-183 OAI.NumberTheory.Transcendence.Tensor.Dual.extend_integer
D 185-209 OAI.NumberTheory.Transcendence.Tensor.Dual.mesh
D 211-273 OAI.NumberTheory.Transcendence.Tensor.Dual.mesh_separate_restricted
D 275-300 OAI.NumberTheory.Transcendence.Tensor.Dual.mesh_separate
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Dual/Symmetric.lean`

```text
D 29-31 OAI.NumberTheory.Transcendence.Tensor.IsSymmetric
D 33-35 OAI.NumberTheory.Transcendence.Tensor.isSymmetric_tpow
D 37-44 OAI.NumberTheory.Transcendence.Tensor.IsSymmetric.factor
D 49-54 OAI.NumberTheory.Transcendence.Tensor.symmetricSpace
D 56-58 OAI.NumberTheory.Transcendence.Tensor.span_le_symmetricSpace
D 60-71 OAI.NumberTheory.Transcendence.Tensor.finrank_symmetricSpace_le
D 73-80 OAI.NumberTheory.Transcendence.Tensor.compress_span
D 127-142 OAI.NumberTheory.Transcendence.Tensor.eventually_compress
D 166-188 OAI.NumberTheory.Transcendence.Tensor.TP.of_mem_zcl
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Flat/Defs.lean`

```text
D 26-27 OAI.NumberTheory.Transcendence.Tensor.Flat.FTP
D 29-33 OAI.NumberTheory.Transcendence.Tensor.Flat.width
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Flat/Geometry.lean`

```text
D 30-30 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.μ
D 32-33 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.integ
D 35-39 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.marginal
D 41-51 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.abs_projection
D 53-59 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.projection_ae
D 63-64 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.support
D 66-72 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.width_eq
D 74-74 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.support_one
D 76-79 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.ins
D 81-83 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.le_support
D 85-93 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.integrable
D 95-98 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.range_three
D 100-125 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.width_triangle
D 127-128 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.width_pair
D 130-166 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.far
D 170-183 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.above OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.casesOn OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.contact OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.h OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.hx OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.mk OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.nearest OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.noConfusion OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.rec OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.recOn OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.repr OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.start OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.x OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.y OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.yx
D 185-185 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.orth
D 187-192 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.projection
D 194-237 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.frame
D 243-243 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.slope
D 245-246 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.win
D 248-256 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.closed_win
D 258-263 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.cover
D 265-267 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.max_diff
D 269-309 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.increment
D 313-320 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Step OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Step.casesOn OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Step.exact_gain OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Step.fresh OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Step.left OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Step.mk OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Step.ne OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Step.rec OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Step.recOn OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Step.right OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Step.sub
D 322-325 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Chain OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Chain.casesOn OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Chain.cons OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Chain.rec OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Chain.recOn OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Chain.refl
D 331-331 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.stage
D 333-350 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.step
D 352-382 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Frame.chain
D 386-394 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.chain
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Flat/Mask.lean`

```text
D 35-59 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.tp_zero_sum
D 61-69 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Mask OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Mask.casesOn OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Mask.diag OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Mask.mk OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Mask.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Mask.noConfusion OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Mask.rec OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Mask.recOn OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Mask.test OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Mask.tp
D 73-73 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Code.Vec
D 74-75 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Code.Group'
D 79-79 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Code.entry
D 81-84 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Code.bounds
D 86-88 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Code.left
D 90-91 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Code.right
D 93-94 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Code.top
D 96-142 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Code.diag
D 144-155 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Code.exists_mask
D 157-170 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Code.bits_group
D 174-209 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.eventually_mask
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Flat/Profile.lean`

```text
D 30-30 OAI.NumberTheory.Transcendence.Tensor.Flat.sh
D 32-46 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.casesOn OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.mk OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.mono OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.noConfusion OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.nonneg OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.prod OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.rec OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.recOn OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.weak OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.zero OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.ρ
D 55-57 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.pull
D 59-60 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.equiv
D 62-76 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.mul
D 78-80 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.pow
D 82-85 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.pure_le
D 87-89 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.one_le
D 91-95 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.le_one
D 97-99 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.smul_le
D 101-101 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.log
D 103-106 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.log_nn
D 108-109 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.rpow_log
D 113-113 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.shPrice
D 115-115 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.overhead
D 117-117 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.overhead_nn
D 119-120 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.shared_ne
D 122-130 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.sh_pow
D 132-141 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.sh_mono
D 143-166 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.sh_eq
D 168-171 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.sh_eq_exp
D 175-189 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.le_of_slow
D 193-193 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.fiber
D 195-195 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.word
D 197-198 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.weight
D 201-204 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.pow_words
D 206-223 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.le_of_weight
D 225-242 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.sum
D 244-245 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.group
D 247-248 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.group_nn
D 250-259 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.group_eq
D 261-269 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.pow_sum
D 271-273 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.pow_rpow_comm
D 275-286 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.sum_le
D 290-291 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.Block
D 294-341 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.Block.extract
D 343-354 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.weight_le
D 356-369 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.direct
D 384-388 OAI.NumberTheory.Transcendence.Tensor.Flat.Push
D 395-398 OAI.NumberTheory.Transcendence.Tensor.Flat.Push.formula
D 400-403 OAI.NumberTheory.Transcendence.Tensor.Flat.Push.res
D 405-410 OAI.NumberTheory.Transcendence.Tensor.Flat.Push.sh_drop
D 412-413 OAI.NumberTheory.Transcendence.Tensor.Flat.Push.wire_mul
D 415-419 OAI.NumberTheory.Transcendence.Tensor.Flat.Push.sh_wire
D 421-433 OAI.NumberTheory.Transcendence.Tensor.Flat.Push.wire_sh
D 442-448 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.overhead_subsingleton
D 457-461 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.wire_eq
D 465-466 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.Good
D 468-469 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.Tight
D 471-479 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.bound_sum
D 483-483 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.Tight.good
D 485-493 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.Good.supply
D 495-499 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.le_exp_of_forall
D 501-518 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.Good.tp
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Flat/Upgrade.lean`

```text
D 34-40 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.L OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.T OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.X OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.casesOn OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.fin OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.mk OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.ne OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.noConfusion OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.rec OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.recOn
D 48-51 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.mul
D 53-56 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.pi
D 58-58 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.pow
D 59-59 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.price
D 61-61 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.ints
D 63-69 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Relay OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Relay.amp OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Relay.budget OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Relay.casesOn OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Relay.int OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Relay.k OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Relay.mk OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Relay.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Relay.noConfusion OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Relay.rec OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Relay.recOn OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Relay.send
D 71-71 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Gives
D 75-77 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Gives.mono
D 79-84 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Gives.push
D 86-89 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Gives.equiv
D 91-91 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Gives.refl
D 93-103 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Gives.price_le
D 105-111 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Gives.sum_amp
D 113-128 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Gives.trans
D 130-131 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Gives.pre
D 132-133 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Gives.post
D 135-150 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Gives.mul
D 152-153 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Gives.carry
D 155-170 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Gives.pi
D 172-173 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Gives.pow0
D 175-180 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Gives.fold_mul
D 193-196 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Done
D 198-201 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Ready
D 203-204 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.price_mul
D 206-207 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.price_pow
D 209-211 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Done.mul
D 222-225 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Ready.mono
D 227-231 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Ready.closed
D 233-235 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Ready.of_done
D 237-246 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Ready.step
D 266-272 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.log_le
D 274-276 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.price_pow_eq
D 278-284 OAI.NumberTheory.Transcendence.Tensor.Flat.Reso.Ready.lower
D 291-294 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.label
D 296-299 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.edge
D 301-303 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.edge_done
D 307-315 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.label_fold
D 317-323 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.edge_fold
D 328-348 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.graft
D 350-387 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.insert_gives
D 391-401 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Step.relay
D 405-419 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Chain.ready
D 421-447 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.ready
D 453-455 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.bool_price
D 457-469 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Step.upper
D 471-475 OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.Chain.upper
D 479-497 OAI.NumberTheory.Transcendence.Tensor.Flat.Profile.Tight.overhead
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Layout.lean`

```text
D 35-39 OAI.NumberTheory.Transcendence.Tensor.Layout OAI.NumberTheory.Transcendence.Tensor.Layout.casesOn OAI.NumberTheory.Transcendence.Tensor.Layout.equivalence OAI.NumberTheory.Transcendence.Tensor.Layout.glue OAI.NumberTheory.Transcendence.Tensor.Layout.mk OAI.NumberTheory.Transcendence.Tensor.Layout.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Layout.noConfusion OAI.NumberTheory.Transcendence.Tensor.Layout.rec OAI.NumberTheory.Transcendence.Tensor.Layout.recOn OAI.NumberTheory.Transcendence.Tensor.Layout.rel OAI.NumberTheory.Transcendence.Tensor.Layout.separate
D 45-48 OAI.NumberTheory.Transcendence.Tensor.Layout.ext OAI.NumberTheory.Transcendence.Tensor.Layout.ext_iff
D 50-52 OAI.NumberTheory.Transcendence.Tensor.Layout.refl
D 54-55 OAI.NumberTheory.Transcendence.Tensor.Layout.symm
D 57-59 OAI.NumberTheory.Transcendence.Tensor.Layout.trans
D 61-67 OAI.NumberTheory.Transcendence.Tensor.Layout.atom
D 69-71 OAI.NumberTheory.Transcendence.Tensor.Layout.rel_atom
D 73-78 OAI.NumberTheory.Transcendence.Tensor.Layout.subsingle
D 80-90 OAI.NumberTheory.Transcendence.Tensor.Layout.prod
D 92-101 OAI.NumberTheory.Transcendence.Tensor.Layout.pi
D 103-110 OAI.NumberTheory.Transcendence.Tensor.Layout.comap
D 112-122 OAI.NumberTheory.Transcendence.Tensor.Layout.map
D 124-124 OAI.NumberTheory.Transcendence.Tensor.Layout.pow
D 126-126 OAI.NumberTheory.Transcendence.Tensor.Layout.wire
D 128-128 OAI.NumberTheory.Transcendence.Tensor.Layout.triple
D 130-130 OAI.NumberTheory.Transcendence.Tensor.Layout.shared
D 138-140 OAI.NumberTheory.Transcendence.Tensor.Layout.rel_prod
D 142-144 OAI.NumberTheory.Transcendence.Tensor.Layout.rel_pi
D 146-148 OAI.NumberTheory.Transcendence.Tensor.Layout.rel_comap
D 150-152 OAI.NumberTheory.Transcendence.Tensor.Layout.rel_map
D 154-154 OAI.NumberTheory.Transcendence.Tensor.Layout.supp
D 156-157 OAI.NumberTheory.Transcendence.Tensor.Layout.rel_of_notMem
D 159-161 OAI.NumberTheory.Transcendence.Tensor.Layout.At
D 163-165 OAI.NumberTheory.Transcendence.Tensor.Layout.Local
D 167-171 OAI.NumberTheory.Transcendence.Tensor.Layout.Pure
D 173-178 OAI.NumberTheory.Transcendence.Tensor.Layout.Res
D 180-182 OAI.NumberTheory.Transcendence.Tensor.Layout.res_iff
D 188-189 OAI.NumberTheory.Transcendence.Tensor.tmul
D 191-193 OAI.NumberTheory.Transcendence.Tensor.tpi
D 195-196 OAI.NumberTheory.Transcendence.Tensor.tpow
D 198-199 OAI.NumberTheory.Transcendence.Tensor.tmul_apply
D 201-203 OAI.NumberTheory.Transcendence.Tensor.tpi_apply
D 205-206 OAI.NumberTheory.Transcendence.Tensor.tpow_apply
D 212-213 OAI.NumberTheory.Transcendence.Tensor.wire
D 215-216 OAI.NumberTheory.Transcendence.Tensor.triple
D 218-221 OAI.NumberTheory.Transcendence.Tensor.shared
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Layout/Basic.lean`

```text
D 20-23 OAI.NumberTheory.Transcendence.Tensor.Layout.supp_atom
D 25-29 OAI.NumberTheory.Transcendence.Tensor.Layout.supp_prod
D 31-35 OAI.NumberTheory.Transcendence.Tensor.Layout.supp_pi
D 37-38 OAI.NumberTheory.Transcendence.Tensor.Layout.supp_pow
D 40-47 OAI.NumberTheory.Transcendence.Tensor.Layout.supp_comap
D 49-59 OAI.NumberTheory.Transcendence.Tensor.Layout.supp_map
D 64-72 OAI.NumberTheory.Transcendence.Tensor.Layout.injOn_rel
D 74-75 OAI.NumberTheory.Transcendence.Tensor.Layout.finite_supp
D 79-81 OAI.NumberTheory.Transcendence.Tensor.Layout.map_id
D 83-89 OAI.NumberTheory.Transcendence.Tensor.Layout.map_comp
D 91-98 OAI.NumberTheory.Transcendence.Tensor.Layout.map_atom
D 100-105 OAI.NumberTheory.Transcendence.Tensor.Layout.map_prod
D 107-111 OAI.NumberTheory.Transcendence.Tensor.Layout.map_pi
D 113-116 OAI.NumberTheory.Transcendence.Tensor.Layout.map_comap
D 118-128 OAI.NumberTheory.Transcendence.Tensor.Layout.map_congr
D 136-136 OAI.NumberTheory.Transcendence.Tensor.Layout.local_id
D 138-138 OAI.NumberTheory.Transcendence.Tensor.Layout.local_const
D 140-140 OAI.NumberTheory.Transcendence.Tensor.Layout.local_fst
D 142-142 OAI.NumberTheory.Transcendence.Tensor.Layout.local_snd
D 144-144 OAI.NumberTheory.Transcendence.Tensor.Layout.local_eval
D 146-146 OAI.NumberTheory.Transcendence.Tensor.Layout.local_comap
D 152-156 OAI.NumberTheory.Transcendence.Tensor.Layout.local_atom_iff
D 158-159 OAI.NumberTheory.Transcendence.Tensor.Layout.at_atom
D 164-165 OAI.NumberTheory.Transcendence.Tensor.Layout.At.local_atom
D 167-169 OAI.NumberTheory.Transcendence.Tensor.Layout.Local.comp
D 171-173 OAI.NumberTheory.Transcendence.Tensor.Layout.At.pull
D 175-176 OAI.NumberTheory.Transcendence.Tensor.Layout.At.then_apply
D 178-180 OAI.NumberTheory.Transcendence.Tensor.Layout.Local.prod
D 182-184 OAI.NumberTheory.Transcendence.Tensor.Layout.local_pi
D 186-187 OAI.NumberTheory.Transcendence.Tensor.Layout.Local.map
D 189-190 OAI.NumberTheory.Transcendence.Tensor.Layout.At.map
D 192-210 OAI.NumberTheory.Transcendence.Tensor.Layout.Local.rel_iff
D 212-214 OAI.NumberTheory.Transcendence.Tensor.Layout.Local.symm
D 216-222 OAI.NumberTheory.Transcendence.Tensor.Layout.local_equiv_iff
D 228-228 OAI.NumberTheory.Transcendence.Tensor.Layout.setoid
D 230-231 OAI.NumberTheory.Transcendence.Tensor.Layout.Leg
D 233-233 OAI.NumberTheory.Transcendence.Tensor.Layout.coord
D 235-237 OAI.NumberTheory.Transcendence.Tensor.Layout.coord_eq_iff
D 239-240 OAI.NumberTheory.Transcendence.Tensor.Layout.coord_surjective
D 242-242 OAI.NumberTheory.Transcendence.Tensor.Layout.at_coord
D 253-254 OAI.NumberTheory.Transcendence.Tensor.Layout.coord_out
D 256-257 OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
D 259-268 OAI.NumberTheory.Transcendence.Tensor.Layout.legEquiv
E 270-271 OAI.NumberTheory.Transcendence.Tensor.Layout.legEquiv_apply
D 273-288 OAI.NumberTheory.Transcendence.Tensor.Layout.legEquivOn
D 294-296 OAI.NumberTheory.Transcendence.Tensor.Layout.local_legEquiv
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Layout/Restrictions.lean`

```text
D 27-28 OAI.NumberTheory.Transcendence.Tensor.Layout.Pure.congr
D 30-31 OAI.NumberTheory.Transcendence.Tensor.Layout.pure_const
D 33-40 OAI.NumberTheory.Transcendence.Tensor.Layout.At.pure
D 42-55 OAI.NumberTheory.Transcendence.Tensor.Layout.Pure.mul
D 57-64 OAI.NumberTheory.Transcendence.Tensor.Layout.pure_prod
D 66-69 OAI.NumberTheory.Transcendence.Tensor.Layout.Pure.pull
D 71-73 OAI.NumberTheory.Transcendence.Tensor.Layout.Pure.tmul
D 75-77 OAI.NumberTheory.Transcendence.Tensor.Layout.pure_tpi
D 79-82 OAI.NumberTheory.Transcendence.Tensor.Layout.Pure.map
D 84-89 OAI.NumberTheory.Transcendence.Tensor.Layout.Pure.hom
D 91-113 OAI.NumberTheory.Transcendence.Tensor.Layout.Pure.factor
D 115-127 OAI.NumberTheory.Transcendence.Tensor.Layout.Pure.factor_nonempty
D 129-131 OAI.NumberTheory.Transcendence.Tensor.Layout.Pure.factor_all
D 135-156 OAI.NumberTheory.Transcendence.Tensor.Layout.pure_eq
D 160-173 OAI.NumberTheory.Transcendence.Tensor.Layout.sum_factor
D 175-201 OAI.NumberTheory.Transcendence.Tensor.Layout.Pure.contract
D 205-207 OAI.NumberTheory.Transcendence.Tensor.Layout.res_kernel
D 209-223 OAI.NumberTheory.Transcendence.Tensor.Layout.Res.trans
D 225-242 OAI.NumberTheory.Transcendence.Tensor.Layout.res_pull_contract
D 244-248 OAI.NumberTheory.Transcendence.Tensor.Layout.res_pull_mul
D 250-252 OAI.NumberTheory.Transcendence.Tensor.Layout.res_pull
D 254-255 OAI.NumberTheory.Transcendence.Tensor.Layout.res_refl
D 257-260 OAI.NumberTheory.Transcendence.Tensor.Layout.res_contract
D 262-264 OAI.NumberTheory.Transcendence.Tensor.Layout.res_mul
D 266-269 OAI.NumberTheory.Transcendence.Tensor.Layout.Res.map
D 271-277 OAI.NumberTheory.Transcendence.Tensor.Layout.Res.hom
D 279-298 OAI.NumberTheory.Transcendence.Tensor.Layout.Res.tmul
D 300-314 OAI.NumberTheory.Transcendence.Tensor.Layout.res_tpi
D 316-318 OAI.NumberTheory.Transcendence.Tensor.Layout.Res.tpow
D 330-349 OAI.NumberTheory.Transcendence.Tensor.Layout.sum_shared_mul
D 351-393 OAI.NumberTheory.Transcendence.Tensor.Layout.res_sum_shared
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Price.lean`

```text
D 28-28 OAI.NumberTheory.Transcendence.Tensor.Plane
D 32-33 OAI.NumberTheory.Transcendence.Tensor.bits
D 35-36 OAI.NumberTheory.Transcendence.Tensor.perim3
D 38-45 OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Wires.E OAI.NumberTheory.Transcendence.Tensor.Wires.alphabet OAI.NumberTheory.Transcendence.Tensor.Wires.casesOn OAI.NumberTheory.Transcendence.Tensor.Wires.dst OAI.NumberTheory.Transcendence.Tensor.Wires.finA OAI.NumberTheory.Transcendence.Tensor.Wires.finE OAI.NumberTheory.Transcendence.Tensor.Wires.mk OAI.NumberTheory.Transcendence.Tensor.Wires.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Wires.noConfusion OAI.NumberTheory.Transcendence.Tensor.Wires.nonempty OAI.NumberTheory.Transcendence.Tensor.Wires.rec OAI.NumberTheory.Transcendence.Tensor.Wires.recOn OAI.NumberTheory.Transcendence.Tensor.Wires.src
D 53-53 OAI.NumberTheory.Transcendence.Tensor.Wires.Index
D 55-56 OAI.NumberTheory.Transcendence.Tensor.Wires.layout
D 58-59 OAI.NumberTheory.Transcendence.Tensor.Wires.tensor
D 61-62 OAI.NumberTheory.Transcendence.Tensor.Wires.cost
D 68-70 OAI.NumberTheory.Transcendence.Tensor.Supply
D 72-75 OAI.NumberTheory.Transcendence.Tensor.ShortSupply
D 77-80 OAI.NumberTheory.Transcendence.Tensor.TP
D 82-87 OAI.NumberTheory.Transcendence.Tensor.Width OAI.NumberTheory.Transcendence.Tensor.Width.casesOn OAI.NumberTheory.Transcendence.Tensor.Width.mk OAI.NumberTheory.Transcendence.Tensor.Width.nonneg OAI.NumberTheory.Transcendence.Tensor.Width.rec OAI.NumberTheory.Transcendence.Tensor.Width.recOn OAI.NumberTheory.Transcendence.Tensor.Width.tp
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Price/Basic.lean`

```text
D 30-34 OAI.NumberTheory.Transcendence.Tensor.bits_nonneg
D 36-37 OAI.NumberTheory.Transcendence.Tensor.bits_congr
D 39-40 OAI.NumberTheory.Transcendence.Tensor.bits_eq
D 42-44 OAI.NumberTheory.Transcendence.Tensor.bits_le_iff
D 46-48 OAI.NumberTheory.Transcendence.Tensor.rpow_bits
D 50-55 OAI.NumberTheory.Transcendence.Tensor.card_le_rpow_bits
D 57-60 OAI.NumberTheory.Transcendence.Tensor.bits_subsingleton
D 62-62 OAI.NumberTheory.Transcendence.Tensor.bits_bool
D 64-66 OAI.NumberTheory.Transcendence.Tensor.bits_fun
D 68-72 OAI.NumberTheory.Transcendence.Tensor.bits_prod
D 85-89 OAI.NumberTheory.Transcendence.Tensor.Wires.map
D 91-93 OAI.NumberTheory.Transcendence.Tensor.Wires.layout_map
D 95-100 OAI.NumberTheory.Transcendence.Tensor.Wires.cost_map_le
D 102-106 OAI.NumberTheory.Transcendence.Tensor.Wires.empty
D 108-113 OAI.NumberTheory.Transcendence.Tensor.Wires.single
D 115-121 OAI.NumberTheory.Transcendence.Tensor.Wires.append
D 123-126 OAI.NumberTheory.Transcendence.Tensor.Wires.cost_append
D 128-129 OAI.NumberTheory.Transcendence.Tensor.Wires.join
D 131-134 OAI.NumberTheory.Transcendence.Tensor.Wires.tensor_join
D 136-141 OAI.NumberTheory.Transcendence.Tensor.Wires.local_join
D 150-151 OAI.NumberTheory.Transcendence.Tensor.Wires.supply
D 153-155 OAI.NumberTheory.Transcendence.Tensor.Supply.mono
D 157-160 OAI.NumberTheory.Transcendence.Tensor.Supply.res
D 162-164 OAI.NumberTheory.Transcendence.Tensor.Supply.pull
D 166-172 OAI.NumberTheory.Transcendence.Tensor.Supply.map
D 174-180 OAI.NumberTheory.Transcendence.Tensor.Supply.tmul
D 182-193 OAI.NumberTheory.Transcendence.Tensor.Layout.Pure.supply
D 195-216 OAI.NumberTheory.Transcendence.Tensor.supply_wire
D 218-220 OAI.NumberTheory.Transcendence.Tensor.Supply.mul
D 222-230 OAI.NumberTheory.Transcendence.Tensor.supply_prod
D 232-236 OAI.NumberTheory.Transcendence.Tensor.supply_tpi
D 238-240 OAI.NumberTheory.Transcendence.Tensor.Supply.tpow
D 244-245 OAI.NumberTheory.Transcendence.Tensor.Supply.short
D 249-251 OAI.NumberTheory.Transcendence.Tensor.ShortSupply.zero
D 253-257 OAI.NumberTheory.Transcendence.Tensor.ShortSupply.mono
D 259-263 OAI.NumberTheory.Transcendence.Tensor.ShortSupply.map
D 265-275 OAI.NumberTheory.Transcendence.Tensor.ShortSupply.res
D 277-279 OAI.NumberTheory.Transcendence.Tensor.ShortSupply.pull
D 281-292 OAI.NumberTheory.Transcendence.Tensor.ShortSupply.tmul
D 294-296 OAI.NumberTheory.Transcendence.Tensor.ShortSupply.mul
D 302-305 OAI.NumberTheory.Transcendence.Tensor.Supply.tp
D 307-307 OAI.NumberTheory.Transcendence.Tensor.Layout.Pure.tp
D 309-309 OAI.NumberTheory.Transcendence.Tensor.Layout.At.tp
D 313-315 OAI.NumberTheory.Transcendence.Tensor.tp_wire
D 319-322 OAI.NumberTheory.Transcendence.Tensor.TP.mono
D 324-324 OAI.NumberTheory.Transcendence.Tensor.TP.congr
D 326-329 OAI.NumberTheory.Transcendence.Tensor.TP.of_forall_lt
D 331-336 OAI.NumberTheory.Transcendence.Tensor.TP.zero
D 338-339 OAI.NumberTheory.Transcendence.Tensor.TP.const
D 341-344 OAI.NumberTheory.Transcendence.Tensor.TP.res
D 346-347 OAI.NumberTheory.Transcendence.Tensor.TP.pull
D 349-359 OAI.NumberTheory.Transcendence.Tensor.TP.map
D 361-368 OAI.NumberTheory.Transcendence.Tensor.TP.mul
D 370-372 OAI.NumberTheory.Transcendence.Tensor.TP.tmul
D 374-375 OAI.NumberTheory.Transcendence.Tensor.TP.smul
D 377-385 OAI.NumberTheory.Transcendence.Tensor.TP.prod
D 387-391 OAI.NumberTheory.Transcendence.Tensor.TP.tpi
D 393-395 OAI.NumberTheory.Transcendence.Tensor.TP.tpow
D 397-400 OAI.NumberTheory.Transcendence.Tensor.TP.contract
D 438-440 OAI.NumberTheory.Transcendence.Tensor.Width.mono
D 442-444 OAI.NumberTheory.Transcendence.Tensor.Width.subset
D 448-462 OAI.NumberTheory.Transcendence.Tensor.TP.sum_res
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Price/Power.lean`

```text
D 29-30 OAI.NumberTheory.Transcendence.Tensor.ShortSupply.congr
D 32-40 OAI.NumberTheory.Transcendence.Tensor.ShortSupply.prod
D 42-54 OAI.NumberTheory.Transcendence.Tensor.ShortSupply.sum
D 56-64 OAI.NumberTheory.Transcendence.Tensor.ShortSupply.format
D 66-75 OAI.NumberTheory.Transcendence.Tensor.ShortSupply.pow_add
D 77-85 OAI.NumberTheory.Transcendence.Tensor.ShortSupply.pow_mul
D 89-90 OAI.NumberTheory.Transcendence.Tensor.Rate
D 92-95 OAI.NumberTheory.Transcendence.Tensor.Rate.mono
D 97-118 OAI.NumberTheory.Transcendence.Tensor.shortSupply_initial
D 120-127 OAI.NumberTheory.Transcendence.Tensor.TP.rate
D 129-135 OAI.NumberTheory.Transcendence.Tensor.TP.of_rate
D 137-148 OAI.NumberTheory.Transcendence.Tensor.Rate.of_tpow
D 150-153 OAI.NumberTheory.Transcendence.Tensor.TP.of_tpow
D 155-181 OAI.NumberTheory.Transcendence.Tensor.ShortSupply.word
D 183-196 OAI.NumberTheory.Transcendence.Tensor.Rate.sum
D 198-211 OAI.NumberTheory.Transcendence.Tensor.tp_of_blocks
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Price/Sums.lean`

```text
D 22-25 OAI.NumberTheory.Transcendence.Tensor.wordType
D 27-33 OAI.NumberTheory.Transcendence.Tensor.perm_of_wordType_eq
D 36-47 OAI.NumberTheory.Transcendence.Tensor.eventually_poly_le
D 50-56 OAI.NumberTheory.Transcendence.Tensor.eventually_bits_types
D 58-88 OAI.NumberTheory.Transcendence.Tensor.bits_wordType_fiber
D 93-104 OAI.NumberTheory.Transcendence.Tensor.res_of_wordType_eq
D 108-139 OAI.NumberTheory.Transcendence.Tensor.tp_sum_length
D 141-148 OAI.NumberTheory.Transcendence.Tensor.TP.sum
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Price/Width.lean`

```text
D 36-55 OAI.NumberTheory.Transcendence.Tensor.TP.shared_of_subset
D 57-63 OAI.NumberTheory.Transcendence.Tensor.TP.shared_of_injective
D 65-76 OAI.NumberTheory.Transcendence.Tensor.TP.shared_of_block
D 78-87 OAI.NumberTheory.Transcendence.Tensor.width_range
D 95-117 OAI.NumberTheory.Transcendence.Tensor.TP.initial
D 125-125 OAI.NumberTheory.Transcendence.Tensor.SharingCycle.Label
D 127-128 OAI.NumberTheory.Transcendence.Tensor.SharingCycle.atTime
D 130-130 OAI.NumberTheory.Transcendence.Tensor.SharingCycle.Track
D 132-138 OAI.NumberTheory.Transcendence.Tensor.SharingCycle.packet
D 140-140 OAI.NumberTheory.Transcendence.Tensor.SharingCycle.Scene
D 142-145 OAI.NumberTheory.Transcendence.Tensor.SharingCycle.valid
D 147-163 OAI.NumberTheory.Transcendence.Tensor.SharingCycle.valid.sum
D 165-169 OAI.NumberTheory.Transcendence.Tensor.SharingCycle.energy
D 171-180 OAI.NumberTheory.Transcendence.Tensor.SharingCycle.valid.energy_eq
D 182-184 OAI.NumberTheory.Transcendence.Tensor.SharingCycle.valid.nonneg
D 186-208 OAI.NumberTheory.Transcendence.Tensor.SharingCycle.zero_iff
D 212-215 OAI.NumberTheory.Transcendence.Tensor.SharingCycle.site
D 217-224 OAI.NumberTheory.Transcendence.Tensor.SharingCycle.edge
D 226-226 OAI.NumberTheory.Transcendence.Tensor.SharingCycle.path
D 228-236 OAI.NumberTheory.Transcendence.Tensor.SharingCycle.price_mask
D 238-253 OAI.NumberTheory.Transcendence.Tensor.SharingCycle.price_weight
D 255-264 OAI.NumberTheory.Transcendence.Tensor.SharingCycle.price
D 272-274 OAI.NumberTheory.Transcendence.Tensor.semiPerim
D 276-277 OAI.NumberTheory.Transcendence.Tensor.semiPerim_nonneg
D 280-313 OAI.NumberTheory.Transcendence.Tensor.width_polygon
D 340-344 OAI.NumberTheory.Transcendence.Tensor.width_triangle
D 346-350 OAI.NumberTheory.Transcendence.Tensor.width_quad
D 352-365 OAI.NumberTheory.Transcendence.Tensor.tp_triple
D 481-491 OAI.NumberTheory.Transcendence.Tensor.ShortSupply.tp
D 493-495 OAI.NumberTheory.Transcendence.Tensor.tp_format
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/AmplifierSpec.lean`

```text
D 26-27 OAI.NumberTheory.Transcendence.Tensor.Robust.ind
D 29-29 OAI.NumberTheory.Transcendence.Tensor.Robust.ind_true
D 31-31 OAI.NumberTheory.Transcendence.Tensor.Robust.ind_false
D 33-33 OAI.NumberTheory.Transcendence.Tensor.Robust.ind_of_true
D 35-35 OAI.NumberTheory.Transcendence.Tensor.Robust.ind_of_false
D 37-38 OAI.NumberTheory.Transcendence.Tensor.Robust.ind_and
D 40-47 OAI.NumberTheory.Transcendence.Tensor.Robust.ind_forall
D 49-59 OAI.NumberTheory.Transcendence.Tensor.Robust.ind_exists
D 61-64 OAI.NumberTheory.Transcendence.Tensor.Robust.Confusable
D 66-77 OAI.NumberTheory.Transcendence.Tensor.Robust.IsRoute OAI.NumberTheory.Transcendence.Tensor.Robust.IsRoute.casesOn OAI.NumberTheory.Transcendence.Tensor.Robust.IsRoute.mk OAI.NumberTheory.Transcendence.Tensor.Robust.IsRoute.rec OAI.NumberTheory.Transcendence.Tensor.Robust.IsRoute.recOn OAI.NumberTheory.Transcendence.Tensor.Robust.IsRoute.sep OAI.NumberTheory.Transcendence.Tensor.Robust.IsRoute.support OAI.NumberTheory.Transcendence.Tensor.Robust.IsRoute.tp
D 79-82 OAI.NumberTheory.Transcendence.Tensor.Robust.CanRoute
D 84-106 OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.H OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.U OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.card OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.casesOn OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.finH OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.finU OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.mk OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.noConfusion OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.nonemptyH OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.place OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.rec OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.recOn OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.route OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.scale
D 110-113 OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifies
D 115-118 OAI.NumberTheory.Transcendence.Tensor.Robust.HasAmplifiers
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/AmplifyPrice.lean`

```text
D 32-43 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Priced.map_power
D 45-55 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Priced.push
D 57-76 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.splitTable_priced
D 78-80 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Priced.mono
D 100-106 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Plan OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Plan.casesOn OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Plan.divisible OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Plan.mk OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Plan.priced OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Plan.rec OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Plan.recOn OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Plan.total
D 108-115 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Survives
D 117-122 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Ready
D 126-133 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Plan.power
D 135-148 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Plan.push
D 150-154 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Controlled.ready
D 160-163 OAI.NumberTheory.Transcendence.Tensor.Robust.target_ind
D 167-223 OAI.NumberTheory.Transcendence.Tensor.Robust.forbid_tile_table
D 226-233 OAI.NumberTheory.Transcendence.Tensor.Robust.slope
D 236-265 OAI.NumberTheory.Transcendence.Tensor.Robust.not_ready_of_discount
D 267-289 OAI.NumberTheory.Transcendence.Tensor.Robust.robustPrice
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/BlockSpec.lean`

```text
D 22-50 OAI.NumberTheory.Transcendence.Tensor.BlockDiscount OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.H OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.I OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.card_le OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.casesOn OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.expansion OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.finH OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.finI OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.mk OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.noConfusion OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.nonemptyH OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.nonemptyI OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.price OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.rec OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.recOn OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.tp OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.z
D 55-59 OAI.NumberTheory.Transcendence.Tensor.BlockObstruction OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.casesOn OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.forbid OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.mk OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.rec OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.recOn
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/Final.lean`

```text
D 52-56 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.perim
D 58-61 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.cost_nn
D 63-66 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.dir
D 68-71 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.corner
D 73-74 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.site
D 78-81 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.site_up
D 83-84 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.downSite
D 86-105 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.perim_down
D 107-108 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.track
D 110-114 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.site_shift
D 116-122 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.displacement
D 124-124 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.bound
D 126-135 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.track_le
D 139-143 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.wires
D 145-145 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.Board
D 147-148 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.inLayout
D 150-151 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.outLayout
D 153-154 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.downLayout
D 156-158 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.auxLayout
D 160-161 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.protocol
D 163-164 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.diag_support
D 166-168 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.in_good
D 172-183 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.out_good
D 185-187 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.at_signal
D 189-198 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.at_up
D 200-208 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.at_down
D 210-219 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.pays_match
D 221-232 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.pays_down
D 234-235 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.connector
D 237-244 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.pays_connect
D 246-247 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.auxCost
D 249-259 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.pays_all_down
D 261-262 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.totalCost
D 264-273 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.pays_protocol
D 275-292 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.extract
D 296-328 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.extend_far
D 330-334 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.sum_tag
D 336-337 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.run
D 339-346 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.sum_run
D 348-349 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.length
D 351-368 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.connector_budget
D 374-385 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.aux_budget
D 387-408 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.hasGrid
D 414-417 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.amplifies
D 419-420 OAI.NumberTheory.Transcendence.Tensor.hasAmplifiers
D 422-424 OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assemblyStep
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/Grid.lean`

```text
D 46-47 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Leg OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Leg.a OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Leg.a.elim OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Leg.b OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Leg.b.elim OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Leg.c OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Leg.c.elim OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Leg.casesOn OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Leg.ctorElim OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Leg.noConfusion OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Leg.rec OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Leg.recOn
D 49-50 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Side OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Side.casesOn OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Side.ctorElim OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Side.d OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Side.d.elim OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Side.h OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Side.h.elim OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Side.noConfusion OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Side.rec OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Side.recOn OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Side.v OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Side.v.elim
D 52-55 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Tag OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Tag.casesOn OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Tag.ctorElim OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Tag.h OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Tag.h.elim OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Tag.lower OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Tag.lower.elim OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Tag.noConfusion OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Tag.rec OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Tag.recOn OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Tag.upper OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Tag.upper.elim OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Tag.v OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Tag.v.elim OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.instDecidableEqTag
D 57-59 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.instFintypeTag
D 61-61 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Point
D 63-64 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.shift
D 66-70 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.up
D 72-76 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.neighbor
D 78-79 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Down
D 81-81 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.opp
D 83-87 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.down
D 89-94 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Side.pos
D 96-99 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Side.neg
D 101-103 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.edge
D 107-110 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Tag.side
D 112-112 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Line
D 116-116 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Line.side
D 118-122 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Line.len
D 124-129 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Line.coord
D 131-133 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Line.bounds
D 135-143 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Line.cell
D 145-147 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Line.endpoint
D 149-151 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Line.step
D 153-172 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Line.cover
D 174-177 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Line.idx
D 179-181 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Line.key_injective
D 185-188 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.intercept
D 190-193 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Line.intercept_cell
D 199-199 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.origin
D 201-230 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.integrate
D 232-257 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.rigid
D 261-261 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Tri
D 263-266 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Leg.read
D 268-268 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.diag
D 270-270 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.read_diag
D 272-273 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Leg.read_sub
D 275-275 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Diagonal
D 277-278 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Diagonal.diag_fst
D 280-282 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Diagonal.read
D 284-286 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Diagonal.sub
D 288-288 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Input
D 290-290 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Output
D 292-293 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Aux
D 295-295 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Ideal
D 297-297 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Paired
D 301-306 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Match
D 308-315 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Valid
D 321-331 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Valid.sub
D 333-339 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Valid.step
D 341-346 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Valid.signal
D 348-349 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Valid.sound
D 351-360 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Valid.ker
D 362-369 OAI.NumberTheory.Transcendence.Tensor.Robust.Grid.Valid.complete
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/Labels.lean`

```text
D 29-37 OAI.NumberTheory.Transcendence.Tensor.Robust.Embedding OAI.NumberTheory.Transcendence.Tensor.Robust.Embedding.casesOn OAI.NumberTheory.Transcendence.Tensor.Robust.Embedding.covers OAI.NumberTheory.Transcendence.Tensor.Robust.Embedding.f OAI.NumberTheory.Transcendence.Tensor.Robust.Embedding.good OAI.NumberTheory.Transcendence.Tensor.Robust.Embedding.inj OAI.NumberTheory.Transcendence.Tensor.Robust.Embedding.loc OAI.NumberTheory.Transcendence.Tensor.Robust.Embedding.mk OAI.NumberTheory.Transcendence.Tensor.Robust.Embedding.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Robust.Embedding.noConfusion OAI.NumberTheory.Transcendence.Tensor.Robust.Embedding.rec OAI.NumberTheory.Transcendence.Tensor.Robust.Embedding.recOn
D 39-48 OAI.NumberTheory.Transcendence.Tensor.Robust.Embedding.trans
D 50-74 OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.pull
D 76-83 OAI.NumberTheory.Transcendence.Tensor.Robust.Label OAI.NumberTheory.Transcendence.Tensor.Robust.Label.A OAI.NumberTheory.Transcendence.Tensor.Robust.Label.add OAI.NumberTheory.Transcendence.Tensor.Robust.Label.casesOn OAI.NumberTheory.Transcendence.Tensor.Robust.Label.fin OAI.NumberTheory.Transcendence.Tensor.Robust.Label.mk OAI.NumberTheory.Transcendence.Tensor.Robust.Label.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Robust.Label.noConfusion OAI.NumberTheory.Transcendence.Tensor.Robust.Label.rec OAI.NumberTheory.Transcendence.Tensor.Robust.Label.recOn OAI.NumberTheory.Transcendence.Tensor.Robust.Label.x OAI.NumberTheory.Transcendence.Tensor.Robust.Label.y OAI.NumberTheory.Transcendence.Tensor.Robust.Label.z
D 90-90 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.Index
D 92-92 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.layout
D 94-94 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.tensor
D 96-96 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.cost
D 100-104 OAI.NumberTheory.Transcendence.Tensor.Robust.Book OAI.NumberTheory.Transcendence.Tensor.Robust.Book.I OAI.NumberTheory.Transcendence.Tensor.Robust.Book.casesOn OAI.NumberTheory.Transcendence.Tensor.Robust.Book.fin OAI.NumberTheory.Transcendence.Tensor.Robust.Book.lab OAI.NumberTheory.Transcendence.Tensor.Robust.Book.mk OAI.NumberTheory.Transcendence.Tensor.Robust.Book.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Robust.Book.noConfusion OAI.NumberTheory.Transcendence.Tensor.Robust.Book.rec OAI.NumberTheory.Transcendence.Tensor.Robust.Book.recOn
D 111-111 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.Index
D 113-113 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.layout
D 115-115 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.tensor
D 117-117 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.cost
D 119-121 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.tensor_ne_zero
D 123-125 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.Representable
D 129-132 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.Representable.pull
D 134-142 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.Representable.single
D 144-149 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.Representable.of_triple
D 151-168 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.Representable.of_wire
D 170-199 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.Representable.pi
D 201-218 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.Representable.prod
D 220-232 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.Representable.of_target
D 236-243 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.diag
D 247-248 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.Similar
D 250-254 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.similar_of_confusable
D 256-264 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.sufficient
D 278-278 OAI.NumberTheory.Transcendence.Tensor.Robust.Cell
D 284-284 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.u
D 285-285 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.v
D 287-289 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.offset
D 291-298 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.norm_offset_le
D 300-302 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.place
D 304-312 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.Extract
D 314-333 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.extract_slices
D 335-339 OAI.NumberTheory.Transcendence.Tensor.Robust.Label.HasGrid
D 347-347 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.Copies
D 349-349 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.Tiles
D 351-352 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.place
D 354-356 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.scale
D 360-392 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.packed_label
D 394-399 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.bundle
D 401-403 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.bundle_cost
D 405-416 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.bundle_good
D 418-448 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.combine
D 450-464 OAI.NumberTheory.Transcendence.Tensor.Robust.Book.amplifies_of_hasGrid
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/Routes.lean`

```text
D 26-28 OAI.NumberTheory.Transcendence.Tensor.Robust.Pays
D 32-32 OAI.NumberTheory.Transcendence.Tensor.Robust.Pays.tp
D 34-35 OAI.NumberTheory.Transcendence.Tensor.Robust.Pays.mono
D 43-45 OAI.NumberTheory.Transcendence.Tensor.Robust.Pays.both
D 47-50 OAI.NumberTheory.Transcendence.Tensor.Robust.Pays.all
D 52-54 OAI.NumberTheory.Transcendence.Tensor.Robust.Pays.both_zero
D 56-60 OAI.NumberTheory.Transcendence.Tensor.Robust.Pays.all_zero
D 62-64 OAI.NumberTheory.Transcendence.Tensor.Robust.Pays.pull
D 66-67 OAI.NumberTheory.Transcendence.Tensor.Robust.Pays.site
D 70-73 OAI.NumberTheory.Transcendence.Tensor.Robust.Pays.eq
D 75-80 OAI.NumberTheory.Transcendence.Tensor.Robust.Pays.projected
D 86-89 OAI.NumberTheory.Transcendence.Tensor.Robust.CanRoute.mono
D 91-115 OAI.NumberTheory.Transcendence.Tensor.Robust.CanRoute.pi
D 117-138 OAI.NumberTheory.Transcendence.Tensor.Robust.CanRoute.pull
D 140-147 OAI.NumberTheory.Transcendence.Tensor.Robust.CanRoute.reindex
D 151-185 OAI.NumberTheory.Transcendence.Tensor.Robust.CanRoute.additive
D 189-191 OAI.NumberTheory.Transcendence.Tensor.Robust.tpi_ne_zero
D 197-217 OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.pow_route
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/Spec.lean`

```text
D 23-44 OAI.NumberTheory.Transcendence.Tensor.IsTarget OAI.NumberTheory.Transcendence.Tensor.IsTarget.casesOn OAI.NumberTheory.Transcendence.Tensor.IsTarget.pi OAI.NumberTheory.Transcendence.Tensor.IsTarget.prod OAI.NumberTheory.Transcendence.Tensor.IsTarget.rec OAI.NumberTheory.Transcendence.Tensor.IsTarget.recOn OAI.NumberTheory.Transcendence.Tensor.IsTarget.reindex OAI.NumberTheory.Transcendence.Tensor.IsTarget.triple OAI.NumberTheory.Transcendence.Tensor.IsTarget.wire
D 46-66 OAI.NumberTheory.Transcendence.Tensor.RobustPrice OAI.NumberTheory.Transcendence.Tensor.RobustPrice.casesOn OAI.NumberTheory.Transcendence.Tensor.RobustPrice.mk OAI.NumberTheory.Transcendence.Tensor.RobustPrice.obstruction OAI.NumberTheory.Transcendence.Tensor.RobustPrice.rec OAI.NumberTheory.Transcendence.Tensor.RobustPrice.recOn
D 72-74 OAI.NumberTheory.Transcendence.Tensor.IsTarget.pow
D 76-82 OAI.NumberTheory.Transcendence.Tensor.IsTarget.finite
D 84-101 OAI.NumberTheory.Transcendence.Tensor.IsTarget.zero_or_one
D 133-134 OAI.NumberTheory.Transcendence.Tensor.Wires.isTarget
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/Table.lean`

```text
D 33-35 OAI.NumberTheory.Transcendence.Tensor.Robust.DivBy
D 41-42 OAI.NumberTheory.Transcendence.Tensor.Robust.DivBy.zero
D 44-45 OAI.NumberTheory.Transcendence.Tensor.Robust.DivBy.one
D 47-49 OAI.NumberTheory.Transcendence.Tensor.Robust.DivBy.neg
D 51-54 OAI.NumberTheory.Transcendence.Tensor.Robust.DivBy.add
D 56-59 OAI.NumberTheory.Transcendence.Tensor.Robust.DivBy.mul
D 61-68 OAI.NumberTheory.Transcendence.Tensor.Robust.DivBy.mono
D 70-78 OAI.NumberTheory.Transcendence.Tensor.Robust.DivBy.sum
D 80-89 OAI.NumberTheory.Transcendence.Tensor.Robust.DivBy.prod
D 95-100 OAI.NumberTheory.Transcendence.Tensor.Robust.Table OAI.NumberTheory.Transcendence.Tensor.Robust.Table.a OAI.NumberTheory.Transcendence.Tensor.Robust.Table.casesOn OAI.NumberTheory.Transcendence.Tensor.Robust.Table.d OAI.NumberTheory.Transcendence.Tensor.Robust.Table.mk OAI.NumberTheory.Transcendence.Tensor.Robust.Table.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Robust.Table.noConfusion OAI.NumberTheory.Transcendence.Tensor.Robust.Table.rec OAI.NumberTheory.Transcendence.Tensor.Robust.Table.recOn OAI.NumberTheory.Transcendence.Tensor.Robust.Table.z
D 106-107 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.row
D 109-110 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.total
D 112-113 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Arch
D 115-116 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Divisible
D 118-122 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.power
D 124-126 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Divisible.power
D 131-133 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.power_row
D 135-138 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.power_total
D 140-146 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Arch.power
D 152-200 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.trim
D 208-211 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.price
D 213-217 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.price_sum
D 219-220 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Priced
D 224-232 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.card_rows_power
D 237-290 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.discount
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/TablePush.lean`

```text
D 27-33 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Controlled
D 39-56 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Controlled.power
D 58-72 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Controlled.norm_sum_le
D 80-84 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.push
D 88-97 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Divisible.push
D 101-104 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.push_row
D 106-109 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.push_total
D 114-126 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.Controlled.push_arch
D 128-135 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.push_total_route
D 153-168 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.splitTable
D 174-178 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.splitTable_marked
D 180-184 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.splitTable_unmarked
D 186-189 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.splitTable_total
D 191-203 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.splitTable_divisible
D 205-264 OAI.NumberTheory.Transcendence.Tensor.Robust.Table.splitTable_controlled
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/TargetPrice.lean`

```text
D 11-25 OAI.NumberTheory.Transcendence.Tensor.IsTarget.tp
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/SensorTwo/FlatSpec.lean`

```text
E 68-70 OAI.NumberTheory.Transcendence.Tensor.SensorTwo.blockTensor
E 72-90 OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatTest OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatTest.bit OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatTest.casesOn OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatTest.directSum OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatTest.mk OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatTest.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatTest.mono OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatTest.noConfusion OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatTest.nonneg OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatTest.prod OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatTest.rec OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatTest.recOn OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatTest.zero OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatTest.ρ
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/SensorTwo/Spec.lean`

Omitted.

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Tropical/Block.lean`

```text
D 30-36 OAI.NumberTheory.Transcendence.Tensor.Tropical.budget
D 45-51 OAI.NumberTheory.Transcendence.Tensor.Tropical.budget_price
D 55-62 OAI.NumberTheory.Transcendence.Tensor.Tropical.dist_le_budget
D 66-78 OAI.NumberTheory.Transcendence.Tensor.Tropical.budget_tx
D 81-85 OAI.NumberTheory.Transcendence.Tensor.Tropical.nonneg_of_tp
D 91-95 OAI.NumberTheory.Transcendence.Tensor.Tropical.Avail.zero
D 97-99 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.exists_one
D 101-114 OAI.NumberTheory.Transcendence.Tensor.Tropical.Sim.trim_powers
D 118-122 OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.Model OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.Model.casesOn OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.Model.eq OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.Model.f OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.Model.inj OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.Model.mk OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.Model.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.Model.noConfusion OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.Model.p OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.Model.rec OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.Model.recOn
D 126-126 OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.target
D 128-129 OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.allowed
D 131-134 OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.layout_target
D 138-138 OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.block
D 140-141 OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.letter
D 143-147 OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.letter_tp
D 152-153 OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.price_nonneg
D 156-170 OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.norm_one_sub
D 173-189 OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.delta_le
D 193-198 OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.alphabet
D 200-205 OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.alphabet_tx
D 207-229 OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.word_avail
D 231-250 OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.play
D 252-287 OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.run
D 290-296 OAI.NumberTheory.Transcendence.Tensor.Tropical.Discount.tx
D 302-319 OAI.NumberTheory.Transcendence.Tensor.Tropical.obstruction
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Tropical/Crossing.lean`

```text
D 31-31 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.S
D 33-34 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.pair
D 36-36 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.cross
D 37-37 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.horiz
D 38-38 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.vert
D 40-42 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.pair_allowed
D 44-47 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.pair_pow
D 49-52 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.pair_price
D 54-60 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.sides
D 62-62 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.boundary
D 64-72 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.boundary_of_mem
D 74-87 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.tx
E 91-91 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square._aux_OAI_NumberTheory_Transcendence_Tensor_Tropical_Crossing___macroRules__private_OAI_NumberTheory_Transcendence_Tensor_Tropical_Crossing_0_OAI_NumberTheory_Transcendence_Tensor_Tropical_Square_termGi_1 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square._aux_OAI_NumberTheory_Transcendence_Tensor_Tropical_Crossing___unexpand_GaussianInt_toComplex_1 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.termGi
D 93-97 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.entry
D 99-102 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.entry_mul
D 104-104 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.Path
D 106-107 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.entryProd
D 109-112 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.re_prod
D 114-121 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.entry_le
D 123-133 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.scaled_re
D 137-138 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.diag
D 140-140 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.same
D 142-148 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.diag_sum
D 150-151 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.amount
D 153-189 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.real_tables
D 191-204 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.tables_of_piece
D 206-212 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.close_real
D 214-255 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.crossingRule
D 257-260 OAI.NumberTheory.Transcendence.Tensor.Tropical.Square.nonTree
D 266-269 OAI.NumberTheory.Transcendence.Tensor.Tropical.assemblyStepBlock
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Tropical/Laws.lean`

```text
D 34-36 OAI.NumberTheory.Transcendence.Tensor.Tropical.distOf
D 40-44 OAI.NumberTheory.Transcendence.Tensor.Tropical.distOf_pull
D 46-46 OAI.NumberTheory.Transcendence.Tensor.Tropical.bits_fin_two
D 48-50 OAI.NumberTheory.Transcendence.Tensor.Tropical.bits_le_bits
D 52-65 OAI.NumberTheory.Transcendence.Tensor.Tropical.Tx.edge_mono
D 67-72 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.edge_compare
D 76-95 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.edge
D 97-100 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.star_price
D 104-114 OAI.NumberTheory.Transcendence.Tensor.Tropical.card_small_of_rate
D 117-147 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.sum_mux
D 149-154 OAI.NumberTheory.Transcendence.Tensor.Tropical.summands
D 157-196 OAI.NumberTheory.Transcendence.Tensor.Tropical.Tx.ordinary_sum
D 198-199 OAI.NumberTheory.Transcendence.Tensor.Tropical.charge
D 201-202 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.charge_nonneg
D 209-210 OAI.NumberTheory.Transcendence.Tensor.Tropical.valOf
D 213-215 OAI.NumberTheory.Transcendence.Tensor.Tropical.valOf_ne
D 218-220 OAI.NumberTheory.Transcendence.Tensor.Tropical.valOf_raw
D 222-237 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.sum_nonzero
D 239-254 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.sum_val
D 257-266 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.val_res
D 269-273 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.val_pow
D 275-299 OAI.NumberTheory.Transcendence.Tensor.Tropical.logPrice
D 305-315 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.wireLaws
D 317-337 OAI.NumberTheory.Transcendence.Tensor.Tropical.closed_distOf
D 342-362 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.insert
D 364-381 OAI.NumberTheory.Transcendence.Tensor.Tropical.wireFamily
D 383-397 OAI.NumberTheory.Transcendence.Tensor.Tropical.pin
D 401-408 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.extend_plane
D 414-415 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.wires
D 417-419 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.wires_allowed
D 421-427 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.wires_map
D 429-431 OAI.NumberTheory.Transcendence.Tensor.Tropical.endpoints
D 433-434 OAI.NumberTheory.Transcendence.Tensor.Tropical.endpoints_finite
D 436-436 OAI.NumberTheory.Transcendence.Tensor.Tropical.src_mem
D 437-437 OAI.NumberTheory.Transcendence.Tensor.Tropical.dst_mem
D 439-448 OAI.NumberTheory.Transcendence.Tensor.Tropical.finite_sites
D 456-480 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.val_supply
D 482-495 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.val_tp
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Tropical/Object.lean`

```text
D 14-20 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.X OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.casesOn OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.finite OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.lay OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.mk OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.ne_zero OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.noConfusion OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.rec OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.recOn OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.val
D 28-28 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.of
D 30-32 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.exists_ne
D 34-36 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.instNonemptyX
D 38-39 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.Iso
D 41-41 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.Iso.refl
D 43-45 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.Iso.symm
D 47-50 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.Iso.trans
D 52-53 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.isoSetoid
D 57-58 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj
D 60-60 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.obj
D 62-63 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.obj_eq
D 70-71 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.exists_rep
D 75-76 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.one
D 78-82 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.prod
D 84-84 OAI.NumberTheory.Transcendence.Tensor.Tropical.instOneObj
D 86-91 OAI.NumberTheory.Transcendence.Tensor.Tropical.instMulObj
D 93-93 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.one_obj
D 95-95 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.prod_obj
D 97-118 OAI.NumberTheory.Transcendence.Tensor.Tropical.instCommMonoidObj
D 122-126 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.pi
D 128-142 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.pi_obj
D 144-144 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.power
D 146-147 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.power_obj
D 151-152 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.map
D 154-156 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.map_prod
D 158-162 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.map_one
D 164-166 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.map_map
D 168-169 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.map_id
D 171-173 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.Iso.map
D 177-184 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.map
D 186-187 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.map_obj
D 189-192 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.map_map
D 194-196 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.map_id
D 200-201 OAI.NumberTheory.Transcendence.Tensor.Tropical.B
D 203-203 OAI.NumberTheory.Transcendence.Tensor.Tropical.B_zero
D 204-204 OAI.NumberTheory.Transcendence.Tensor.Tropical.B_pos
D 205-205 OAI.NumberTheory.Transcendence.Tensor.Tropical.B_nn
D 206-206 OAI.NumberTheory.Transcendence.Tensor.Tropical.B_mono
D 207-207 OAI.NumberTheory.Transcendence.Tensor.Tropical.one_le_B
D 208-208 OAI.NumberTheory.Transcendence.Tensor.Tropical.B_add
D 209-209 OAI.NumberTheory.Transcendence.Tensor.Tropical.B_mul
D 210-211 OAI.NumberTheory.Transcendence.Tensor.Tropical.B_inv_mono
D 213-214 OAI.NumberTheory.Transcendence.Tensor.Tropical.exists_le_B
D 216-219 OAI.NumberTheory.Transcendence.Tensor.Tropical.exists_forall_le_B
D 221-224 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.Bounded OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.Bounded.card OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.Bounded.casesOn OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.Bounded.lower OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.Bounded.mk OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.Bounded.norm_le OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.Bounded.rec OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.Bounded.recOn
D 230-233 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.Bounded.mono
D 235-242 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.Bounded.iso
D 244-252 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.exists_bounded
D 254-257 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.bounded_one
D 259-275 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.Bounded.prod
D 277-278 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.Bounded.map
D 280-287 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.lower_factor
D 295-297 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.Bounded
D 299-299 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.bounded_obj
D 301-303 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.Bounded.mono
D 305-307 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.exists_bounded
D 309-309 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.bounded_one
D 311-314 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.Bounded.mul
D 316-319 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.Bounded.pow
D 321-329 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.bounded_prod
D 331-333 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.Bounded.map
D 339-343 OAI.NumberTheory.Transcendence.Tensor.Tropical.Mode OAI.NumberTheory.Transcendence.Tensor.Tropical.Mode.casesOn OAI.NumberTheory.Transcendence.Tensor.Tropical.Mode.ctorElim OAI.NumberTheory.Transcendence.Tensor.Tropical.Mode.mod OAI.NumberTheory.Transcendence.Tensor.Tropical.Mode.mod.elim OAI.NumberTheory.Transcendence.Tensor.Tropical.Mode.noConfusion OAI.NumberTheory.Transcendence.Tensor.Tropical.Mode.rec OAI.NumberTheory.Transcendence.Tensor.Tropical.Mode.recOn OAI.NumberTheory.Transcendence.Tensor.Tropical.Mode.strict OAI.NumberTheory.Transcendence.Tensor.Tropical.Mode.strict.elim
D 349-354 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.Allowed
D 356-356 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.allowed_obj
D 358-360 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.allowed_strict
D 362-364 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.allowed_one
D 366-373 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.Allowed.mul
D 375-378 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.Allowed.pow
D 380-385 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.allowed_prod
D 387-390 OAI.NumberTheory.Transcendence.Tensor.Tropical.Obj.Allowed.map
D 400-404 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.edge
D 408-415 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.edge_allowed
D 417-420 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.map_edge
D 422-428 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.edge_equiv
D 430-438 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.edge_pow
D 442-444 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.star
D 446-446 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.star_obj
D 448-450 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.star_allowed
D 452-454 OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.star_pow
D 460-464 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes
D 466-471 OAI.NumberTheory.Transcendence.Tensor.Tropical.norm_total_le
D 477-480 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.iff_sum
D 482-483 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.congr
D 485-487 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.mono
D 489-492 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.map
D 494-499 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.pull
D 501-508 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.source
D 510-522 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.local_mul
D 524-526 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.refl
D 528-539 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.factor
D 541-546 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.of_dvd
D 548-566 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.prod
D 568-571 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.change_target
D 573-581 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.power
D 583-586 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.exists_of_res
D 588-608 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.post
D 610-663 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.mux
D 665-690 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.from_star
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Tropical/Separation.lean`

```text
D 13-14 OAI.NumberTheory.Transcendence.Tensor.Tropical.SupDistrib OAI.NumberTheory.Transcendence.Tensor.Tropical.SupDistrib.casesOn OAI.NumberTheory.Transcendence.Tensor.Tropical.SupDistrib.mk OAI.NumberTheory.Transcendence.Tensor.Tropical.SupDistrib.rec OAI.NumberTheory.Transcendence.Tensor.Tropical.SupDistrib.recOn OAI.NumberTheory.Transcendence.Tensor.Tropical.SupDistrib.sup_mul
D 16-17 OAI.NumberTheory.Transcendence.Tensor.Tropical.SupDistrib.mul_sup
D 19-25 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.casesOn OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.mk OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.mul_right OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.of_le OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.one_le OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.rec OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.recOn OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.sup_le OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.trans
D 27-31 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.casesOn OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.mk OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.mono OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.mul OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.rec OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.recOn OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.sup
D 33-34 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPowerUnit
D 36-38 OAI.NumberTheory.Transcendence.Tensor.Tropical.catalytic
D 46-46 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.refl
D 48-50 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.mul_left
D 52-53 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.mul
D 58-59 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.le_mul_right
D 61-64 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.pow
D 66-69 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.pow_mono
D 80-87 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.reuse
D 89-93 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.powers_of_catalytic
D 101-102 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.one
D 104-105 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.nonneg
D 107-110 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.pow
D 112-117 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.prod
D 119-120 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.weaken
D 122-125 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.scale
D 129-132 OAI.NumberTheory.Transcendence.Tensor.Tropical.isPrice_zero
D 134-145 OAI.NumberTheory.Transcendence.Tensor.Tropical.isClosed_price
D 147-157 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.isCompact_price
D 161-162 OAI.NumberTheory.Transcendence.Tensor.Tropical.CancelOrder OAI.NumberTheory.Transcendence.Tensor.Tropical.CancelOrder.cancel OAI.NumberTheory.Transcendence.Tensor.Tropical.CancelOrder.casesOn OAI.NumberTheory.Transcendence.Tensor.Tropical.CancelOrder.mk OAI.NumberTheory.Transcendence.Tensor.Tropical.CancelOrder.rec OAI.NumberTheory.Transcendence.Tensor.Tropical.CancelOrder.recOn OAI.NumberTheory.Transcendence.Tensor.Tropical.CancelOrder.toCompatible
D 164-165 OAI.NumberTheory.Transcendence.Tensor.Tropical.TotalOrder OAI.NumberTheory.Transcendence.Tensor.Tropical.TotalOrder.casesOn OAI.NumberTheory.Transcendence.Tensor.Tropical.TotalOrder.mk OAI.NumberTheory.Transcendence.Tensor.Tropical.TotalOrder.rec OAI.NumberTheory.Transcendence.Tensor.Tropical.TotalOrder.recOn OAI.NumberTheory.Transcendence.Tensor.Tropical.TotalOrder.toCancelOrder OAI.NumberTheory.Transcendence.Tensor.Tropical.TotalOrder.total
D 168-169 OAI.NumberTheory.Transcendence.Tensor.Tropical.le_catalytic
D 171-194 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.catalytic_cancelOrder
D 196-198 OAI.NumberTheory.Transcendence.Tensor.Tropical.impose
D 200-201 OAI.NumberTheory.Transcendence.Tensor.Tropical.le_impose
D 203-206 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.impose_self
D 208-212 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.expand_impose
D 217-240 OAI.NumberTheory.Transcendence.Tensor.Tropical.CancelOrder.imposed
D 242-255 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.sup_pow_le
D 257-272 OAI.NumberTheory.Transcendence.Tensor.Tropical.CancelOrder.of_both
D 276-280 OAI.NumberTheory.Transcendence.Tensor.Tropical.BadDirected
D 282-304 OAI.NumberTheory.Transcendence.Tensor.Tropical.CancelOrder.directedUnion
D 306-327 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.exists_total
D 331-340 OAI.NumberTheory.Transcendence.Tensor.Tropical.le_of_amortized
D 343-346 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPowerUnit.mono
D 352-361 OAI.NumberTheory.Transcendence.Tensor.Tropical.TotalOrder.bracket
D 365-370 OAI.NumberTheory.Transcendence.Tensor.Tropical.TotalOrder.pow_reflect
D 374-391 OAI.NumberTheory.Transcendence.Tensor.Tropical.TotalOrder.slope
D 393-425 OAI.NumberTheory.Transcendence.Tensor.Tropical.TotalOrder.normalize
D 431-446 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.weak_separate
D 448-454 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.catalytic_comparison
D 456-463 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.iterates
D 467-473 OAI.NumberTheory.Transcendence.Tensor.Tropical.Constraints OAI.NumberTheory.Transcendence.Tensor.Tropical.Constraints.casesOn OAI.NumberTheory.Transcendence.Tensor.Tropical.Constraints.mk OAI.NumberTheory.Transcendence.Tensor.Tropical.Constraints.mul OAI.NumberTheory.Transcendence.Tensor.Tropical.Constraints.mul_upper OAI.NumberTheory.Transcendence.Tensor.Tropical.Constraints.one OAI.NumberTheory.Transcendence.Tensor.Tropical.Constraints.rec OAI.NumberTheory.Transcendence.Tensor.Tropical.Constraints.recOn OAI.NumberTheory.Transcendence.Tensor.Tropical.Constraints.sup OAI.NumberTheory.Transcendence.Tensor.Tropical.Constraints.upper
D 475-476 OAI.NumberTheory.Transcendence.Tensor.Tropical.Consistent
D 480-483 OAI.NumberTheory.Transcendence.Tensor.Tropical.Constraints.pow
D 485-488 OAI.NumberTheory.Transcendence.Tensor.Tropical.Constraints.pow_upper
D 490-508 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.total_consistent
D 510-547 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.extend
D 554-574 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.extend_image
D 576-580 OAI.NumberTheory.Transcendence.Tensor.Tropical.UpperJoin OAI.NumberTheory.Transcendence.Tensor.Tropical.UpperJoin.casesOn OAI.NumberTheory.Transcendence.Tensor.Tropical.UpperJoin.join OAI.NumberTheory.Transcendence.Tensor.Tropical.UpperJoin.rec OAI.NumberTheory.Transcendence.Tensor.Tropical.UpperJoin.recOn OAI.NumberTheory.Transcendence.Tensor.Tropical.UpperJoin.single
D 582-589 OAI.NumberTheory.Transcendence.Tensor.Tropical.UpperJoin.mul
D 591-629 OAI.NumberTheory.Transcendence.Tensor.Tropical.Compatible.extend_move
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Tropical/Simulation.lean`

```text
E 11-11 OAI.NumberTheory.Transcendence.Tensor.Tropical._aux_OAI_NumberTheory_Transcendence_Tensor_Tropical_Simulation___macroRules__private_OAI_NumberTheory_Transcendence_Tensor_Tropical_Simulation_0_OAI_NumberTheory_Transcendence_Tensor_Tropical_termGi_1 OAI.NumberTheory.Transcendence.Tensor.Tropical._aux_OAI_NumberTheory_Transcendence_Tensor_Tropical_Simulation___unexpand_GaussianInt_toComplex_1 OAI.NumberTheory.Transcendence.Tensor.Tropical.termGi
D 16-17 OAI.NumberTheory.Transcendence.Tensor.Tropical.Dyadic
D 19-22 OAI.NumberTheory.Transcendence.Tensor.Tropical.Close
D 24-24 OAI.NumberTheory.Transcendence.Tensor.Tropical.inv_B_nn
D 26-27 OAI.NumberTheory.Transcendence.Tensor.Tropical.B_mul_inv
D 29-30 OAI.NumberTheory.Transcendence.Tensor.Tropical.half_B
D 35-36 OAI.NumberTheory.Transcendence.Tensor.Tropical.Close.of_norm
D 38-41 OAI.NumberTheory.Transcendence.Tensor.Tropical.Close.refl
D 43-51 OAI.NumberTheory.Transcendence.Tensor.Tropical.Close.mono
D 53-64 OAI.NumberTheory.Transcendence.Tensor.Tropical.Close.sum
D 66-76 OAI.NumberTheory.Transcendence.Tensor.Tropical.Close.trans
D 78-89 OAI.NumberTheory.Transcendence.Tensor.Tropical.Close.mul
D 91-99 OAI.NumberTheory.Transcendence.Tensor.Tropical.Close.mul_bit
D 105-143 OAI.NumberTheory.Transcendence.Tensor.Tropical.bounded_factors
D 145-148 OAI.NumberTheory.Transcendence.Tensor.Tropical.norm_prod_B
D 150-173 OAI.NumberTheory.Transcendence.Tensor.Tropical.perturb_prod
D 175-186 OAI.NumberTheory.Transcendence.Tensor.Tropical.exists_dyadic
D 192-193 OAI.NumberTheory.Transcendence.Tensor.Tropical.roundCost
D 195-226 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.round_factors
D 228-250 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.round_kernel
D 256-258 OAI.NumberTheory.Transcendence.Tensor.Tropical.Avail
D 260-264 OAI.NumberTheory.Transcendence.Tensor.Tropical.Sim
D 269-271 OAI.NumberTheory.Transcendence.Tensor.Tropical.Avail.sim
D 273-274 OAI.NumberTheory.Transcendence.Tensor.Tropical.Realizes.sim
D 278-280 OAI.NumberTheory.Transcendence.Tensor.Tropical.Sim.congr
D 282-288 OAI.NumberTheory.Transcendence.Tensor.Tropical.Sim.mono
D 290-293 OAI.NumberTheory.Transcendence.Tensor.Tropical.Sim.of_strict
D 295-298 OAI.NumberTheory.Transcendence.Tensor.Tropical.Sim.of_close
D 300-305 OAI.NumberTheory.Transcendence.Tensor.Tropical.Sim.pull
D 307-310 OAI.NumberTheory.Transcendence.Tensor.Tropical.Sim.iso
D 312-320 OAI.NumberTheory.Transcendence.Tensor.Tropical.Sim.relocate
D 322-331 OAI.NumberTheory.Transcendence.Tensor.Tropical.Sim.prod
D 333-346 OAI.NumberTheory.Transcendence.Tensor.Tropical.Sim.sum
D 348-359 OAI.NumberTheory.Transcendence.Tensor.Tropical.Sim.post
D 361-369 OAI.NumberTheory.Transcendence.Tensor.Tropical.Sim.realize
D 371-372 OAI.NumberTheory.Transcendence.Tensor.Tropical.Sim.inner
D 374-385 OAI.NumberTheory.Transcendence.Tensor.Tropical.Sim.compose
D 387-403 OAI.NumberTheory.Transcendence.Tensor.Tropical.Sim.expand
D 411-413 OAI.NumberTheory.Transcendence.Tensor.Tropical.Play
D 417-421 OAI.NumberTheory.Transcendence.Tensor.Tropical.Play.mk
D 423-424 OAI.NumberTheory.Transcendence.Tensor.Tropical.Play.singleton
D 426-428 OAI.NumberTheory.Transcendence.Tensor.Tropical.Play.mono
D 430-431 OAI.NumberTheory.Transcendence.Tensor.Tropical.Play.of_subset
D 433-439 OAI.NumberTheory.Transcendence.Tensor.Tropical.Play.of_dvd
D 441-450 OAI.NumberTheory.Transcendence.Tensor.Tropical.Play.mul
D 452-458 OAI.NumberTheory.Transcendence.Tensor.Tropical.Play.map
D 460-467 OAI.NumberTheory.Transcendence.Tensor.Tropical.Play.retract
D 473-476 OAI.NumberTheory.Transcendence.Tensor.Tropical.Run
D 478-480 OAI.NumberTheory.Transcendence.Tensor.Tropical.ExpBound
D 486-487 OAI.NumberTheory.Transcendence.Tensor.Tropical.Run.of_subset
D 489-491 OAI.NumberTheory.Transcendence.Tensor.Tropical.Run.of_strict
D 493-501 OAI.NumberTheory.Transcendence.Tensor.Tropical.Run.union
D 503-506 OAI.NumberTheory.Transcendence.Tensor.Tropical.Run.mul
D 508-516 OAI.NumberTheory.Transcendence.Tensor.Tropical.Run.of_dvd
D 518-524 OAI.NumberTheory.Transcendence.Tensor.Tropical.Run.expand
D 526-546 OAI.NumberTheory.Transcendence.Tensor.Tropical.Run.compose
D 550-551 OAI.NumberTheory.Transcendence.Tensor.Tropical.tendsto_divide
D 553-565 OAI.NumberTheory.Transcendence.Tensor.Tropical.Run.sample
D 567-571 OAI.NumberTheory.Transcendence.Tensor.Tropical.ExpBound.sample
D 573-581 OAI.NumberTheory.Transcendence.Tensor.Tropical.ExpBound.union
D 583-592 OAI.NumberTheory.Transcendence.Tensor.Tropical.ExpBound.mul
D 594-599 OAI.NumberTheory.Transcendence.Tensor.Tropical.expBound_const
D 601-603 OAI.NumberTheory.Transcendence.Tensor.Tropical.expBound_ray
D 605-608 OAI.NumberTheory.Transcendence.Tensor.Tropical.ExpBound.map
D 610-616 OAI.NumberTheory.Transcendence.Tensor.Tropical.Run.power_res
D 618-627 OAI.NumberTheory.Transcendence.Tensor.Tropical.ExpBound.from_star
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/Tropical/Trajectory.lean`

```text
D 14-19 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.allowed OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.atN OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.bound OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.casesOn OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.ext OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.ext_iff OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.mk OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.noConfusion OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.nonempty OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.rec OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.recOn
D 28-29 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.extn
D 31-31 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.instPartialOrder
D 33-42 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.instSemilatticeSup
D 44-48 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.konst
D 50-50 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.instOne
D 52-61 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.instMul
D 63-67 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.instCommMonoid
D 69-70 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.instSupDistrib
D 72-75 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.eval
D 79-80 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.mul_atN
D 82-83 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.pow_atN
D 88-88 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.le_iff
D 90-100 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.map
D 102-103 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.map_atN
D 105-106 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.map_sup
D 108-111 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.map_map
D 113-115 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.map_id
D 117-125 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.sample
D 127-128 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.sample_atN
D 130-139 OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.lift
D 143-146 OAI.NumberTheory.Transcendence.Tensor.Tropical.Tx
D 150-150 OAI.NumberTheory.Transcendence.Tensor.Tropical.Tx.of_le
D 152-153 OAI.NumberTheory.Transcendence.Tensor.Tropical.Tx.of_dvd
D 157-160 OAI.NumberTheory.Transcendence.Tensor.Tropical.Tx.trans
D 162-170 OAI.NumberTheory.Transcendence.Tensor.Tropical.tx_compatible
D 172-175 OAI.NumberTheory.Transcendence.Tensor.Tropical.Tx.map
D 177-179 OAI.NumberTheory.Transcendence.Tensor.Tropical.Tx.sample
D 181-187 OAI.NumberTheory.Transcendence.Tensor.Tropical.Tx.konst
D 189-197 OAI.NumberTheory.Transcendence.Tensor.Tropical.Tx.drop
D 202-207 OAI.NumberTheory.Transcendence.Tensor.Tropical.ray
D 211-212 OAI.NumberTheory.Transcendence.Tensor.Tropical.ray_atN
D 214-215 OAI.NumberTheory.Transcendence.Tensor.Tropical.ray_one
D 217-221 OAI.NumberTheory.Transcendence.Tensor.Tropical.ray_mul
D 223-227 OAI.NumberTheory.Transcendence.Tensor.Tropical.ray_pow
D 229-235 OAI.NumberTheory.Transcendence.Tensor.Tropical.ray_prod
D 237-240 OAI.NumberTheory.Transcendence.Tensor.Tropical.map_ray
D 242-244 OAI.NumberTheory.Transcendence.Tensor.Tropical.lift_ray
D 246-251 OAI.NumberTheory.Transcendence.Tensor.Tropical.Tx.ray_res
D 253-263 OAI.NumberTheory.Transcendence.Tensor.Tropical.star_unit
D 270-274 OAI.NumberTheory.Transcendence.Tensor.Tropical.Stable OAI.NumberTheory.Transcendence.Tensor.Tropical.Stable.casesOn OAI.NumberTheory.Transcendence.Tensor.Tropical.Stable.entry OAI.NumberTheory.Transcendence.Tensor.Tropical.Stable.exit OAI.NumberTheory.Transcendence.Tensor.Tropical.Stable.mk OAI.NumberTheory.Transcendence.Tensor.Tropical.Stable.rec OAI.NumberTheory.Transcendence.Tensor.Tropical.Stable.recOn
D 276-297 OAI.NumberTheory.Transcendence.Tensor.Tropical.Stable.compare
D 301-307 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.extend_strict
D 311-313 OAI.NumberTheory.Transcendence.Tensor.Tropical.Moves
D 317-319 OAI.NumberTheory.Transcendence.Tensor.Tropical.Moves.retract
D 321-324 OAI.NumberTheory.Transcendence.Tensor.Tropical.Moves.sup
D 326-329 OAI.NumberTheory.Transcendence.Tensor.Tropical.Moves.transfer
D 331-350 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.site_extend
D 352-356 OAI.NumberTheory.Transcendence.Tensor.Tropical.IsPrice.comap
D 360-364 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.allowed OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.casesOn OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.letter OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.mk OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.noConfusion OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.pos OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.rec OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.recOn OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.weight
D 370-370 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.cost
D 372-372 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.pack
D 374-374 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.pack_zero
D 375-375 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.cost_zero
D 377-378 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.pack_add
D 380-381 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.cost_add
D 383-385 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.pack_scale
D 387-390 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.cost_scale
D 392-393 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.pack_allowed
D 395-397 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.cost_mono
D 399-401 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.le_cost
D 403-404 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.pack_dvd
D 406-407 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.menu
D 409-415 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.pow_mem
D 417-418 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.one_mem
D 420-422 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.menu_mono
D 424-428 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.mul_mem
D 430-439 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.menu_pow
D 441-452 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.word_mem
D 454-463 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.counts_bounded
D 465-469 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.finite_cost
D 471-483 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.traj
D 485-485 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.traj_atN
D 487-491 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.asStrict
D 497-538 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.split_budget
D 542-551 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.tx_split
D 553-566 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.stable
D 572-594 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.price_letter_le
D 597-604 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.price_pack_le
D 607-621 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.rounded_pack
D 624-653 OAI.NumberTheory.Transcendence.Tensor.Tropical.Basket.price_le
D 657-675 OAI.NumberTheory.Transcendence.Tensor.Tropical.stable_ray
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Comparison.lean`

```text
D 27-28 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.HasPlane
D 36-48 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Local.shifted
D 52-58 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.isometry_of_dim
D 60-72 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Local.line
D 74-86 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Local.acute
D 90-93 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.SectorLaws OAI.NumberTheory.Transcendence.Tensor.WireGeometry.SectorLaws.acute OAI.NumberTheory.Transcendence.Tensor.WireGeometry.SectorLaws.casesOn OAI.NumberTheory.Transcendence.Tensor.WireGeometry.SectorLaws.mk OAI.NumberTheory.Transcendence.Tensor.WireGeometry.SectorLaws.quadratic OAI.NumberTheory.Transcendence.Tensor.WireGeometry.SectorLaws.rec OAI.NumberTheory.Transcendence.Tensor.WireGeometry.SectorLaws.recOn
D 95-108 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.sector_E
D 110-128 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.sector_N
D 132-151 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.patch
D 153-173 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.sector
D 179-181 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Tight
D 183-197 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.tighten
D 201-227 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Tight.scaling
D 231-260 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.glue
D 262-292 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.comparisons
D 296-300 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Family.cat
D 302-333 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Family.plane
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Crossing.lean`

```text
D 14-14 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.W
D 15-15 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.wl
D 16-16 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Quad
D 17-17 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.rev
D 21-23 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Cut OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Cut.casesOn OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Cut.left OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Cut.mk OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Cut.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Cut.noConfusion OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Cut.rec OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Cut.recOn OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Cut.right
D 25-26 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Cut.eval
D 28-29 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Works
D 35-39 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.CutSizes
D 41-66 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.shifted
D 68-72 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.nonempty_of_bits_eq
D 74-75 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Cut.sub
D 77-84 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Works.sub
D 86-128 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.unbalanced
D 132-135 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.w_ne
D 137-139 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.tmul_ne
D 145-146 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.Charge
D 153-153 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.bound
D 155-168 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.winner
D 172-180 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.Charge.res
D 182-184 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.Charge.pull
D 186-188 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.Charge.contract
D 190-196 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.Charge.mul
D 198-203 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.Charge.add
D 207-215 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.equiv
D 217-219 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.wire_charge
D 221-223 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.at_charge
D 227-234 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.Charge.send
D 238-245 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.move_first
D 247-250 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.triangle
D 252-258 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.comm
D 260-265 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.self
D 267-268 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.nonneg
D 274-282 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.centered
D 284-285 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.cost
D 287-301 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.cut
D 303-306 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.cut_rev
D 310-345 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.crossing
D 373-374 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.placed
D 376-380 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.Landscape
D 382-396 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.landscape_d
D 400-411 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.Landscape.swap
D 415-419 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.PullTo
D 421-429 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.null_pull
D 431-448 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.pull_of_routes
D 450-453 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.SplitGoal
D 459-463 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.insertCut
D 467-477 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.charge_insert
D 481-500 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.price_insert_sum
D 502-555 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.split_finite
D 561-601 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.Landscape.split
D 619-631 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.Landscape.single
D 635-638 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.PullTo.start
D 640-642 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.PullTo.stop
D 644-653 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.Landscape.couple
D 655-690 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.Landscape.joint
D 694-703 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Defs.lean`

```text
D 22-24 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Distance
D 28-29 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Distance.pull
D 31-35 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.IsPseudo OAI.NumberTheory.Transcendence.Tensor.WireGeometry.IsPseudo.casesOn OAI.NumberTheory.Transcendence.Tensor.WireGeometry.IsPseudo.comm OAI.NumberTheory.Transcendence.Tensor.WireGeometry.IsPseudo.mk OAI.NumberTheory.Transcendence.Tensor.WireGeometry.IsPseudo.rec OAI.NumberTheory.Transcendence.Tensor.WireGeometry.IsPseudo.recOn OAI.NumberTheory.Transcendence.Tensor.WireGeometry.IsPseudo.self OAI.NumberTheory.Transcendence.Tensor.WireGeometry.IsPseudo.triangle
D 37-41 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.IsPseudo.space
D 46-48 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.NonTree
D 50-52 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Between
D 54-67 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.WireLaws OAI.NumberTheory.Transcendence.Tensor.WireGeometry.WireLaws.casesOn OAI.NumberTheory.Transcendence.Tensor.WireGeometry.WireLaws.convex OAI.NumberTheory.Transcendence.Tensor.WireGeometry.WireLaws.crossing OAI.NumberTheory.Transcendence.Tensor.WireGeometry.WireLaws.mk OAI.NumberTheory.Transcendence.Tensor.WireGeometry.WireLaws.rec OAI.NumberTheory.Transcendence.Tensor.WireGeometry.WireLaws.recOn OAI.NumberTheory.Transcendence.Tensor.WireGeometry.WireLaws.toIsPseudo
D 69-82 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Family OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Family.casesOn OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Family.closed OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Family.good OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Family.insert OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Family.laws OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Family.mk OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Family.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Family.noConfusion OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Family.pull OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Family.rec OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Family.recOn OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Family.smul
D 84-96 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Constraint OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Constraint.casesOn OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Constraint.closed OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Constraint.good OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Constraint.holds OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Constraint.insert OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Constraint.mk OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Constraint.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Constraint.noConfusion OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Constraint.pull OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Constraint.rec OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Constraint.recOn
D 98-115 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.casesOn OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.extend OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.mk OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.plane OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.rec OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.recOn
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Kirsz.lean`

```text
D 29-38 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.dist_move
D 40-53 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.min_flip
D 58-61 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.feasible
D 65-93 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.feasible.compact
D 95-120 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.feasible.move
D 122-154 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.insert
D 161-199 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.extend
D 201-207 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/LogPrice.lean`

```text
D 12-29 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.add OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.casesOn OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.d OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.mk OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.noConfusion OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.penalty OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.penalty_nonneg OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.pow OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.prod OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.rec OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.recOn OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.restriction OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.val OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice.wire
D 31-32 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.casesOn OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.laws OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.mk OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.rec OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.recOn
```

### `vendor/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Realize.lean`

```text
D 19-21 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.IsPseudo.nonneg
D 23-25 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Distance.of_pull_eq
D 27-28 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Distance.continuous_pull
D 30-32 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Local
D 36-43 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Local.laws
D 45-47 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Local.busemann
D 49-52 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.local_closed
D 56-58 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Term OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Term.below OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Term.brecOn OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Term.casesOn OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Term.ctorElim OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Term.leaf OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Term.leaf.elim OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Term.leaf.noConfusion OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Term.mix OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Term.mix.elim OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Term.mix.noConfusion OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Term.noConfusion OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Term.rec OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Term.recOn
D 62-64 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.height
D 66-69 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Request OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Request.a OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Request.b OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Request.casesOn OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Request.mk OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Request.mk.noConfusion OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Request.noConfusion OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Request.rec OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Request.recOn OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Request.t
D 71-71 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Request.z
D 73-75 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Request.lt
D 77-78 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.req
D 80-82 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.req_closed
D 86-130 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.satisfy_finite
D 132-144 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.satisfy_all
D 148-174 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.geodesic_of_fraction
D 176-195 OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Family.realize
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/Boundary/AuxiliaryCoordinates.lean`

```text
D 39-39 OAI.NumberTheory.Vojta.Geometry.Boundary.noise
D 41-60 OAI.NumberTheory.Vojta.Geometry.Boundary.noise_little
D 63-80 OAI.NumberTheory.Vojta.Geometry.Boundary.noise_uncountable
D 89-93 OAI.NumberTheory.Vojta.Geometry.Boundary.countable_field_adjoin
D 95-106 OAI.NumberTheory.Vojta.Geometry.Boundary.exists_indep_in
D 118-123 OAI.NumberTheory.Vojta.Geometry.Boundary.ld_mul
D 125-129 OAI.NumberTheory.Vojta.Geometry.Boundary.ld_zpow
D 131-155 OAI.NumberTheory.Vojta.Geometry.Boundary.jac_expand
D 170-175 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.GoodAux OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.GoodAux.casesOn OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.GoodAux.identity OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.GoodAux.mk OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.GoodAux.moderate OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.GoodAux.ne OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.GoodAux.rec OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.GoodAux.recOn OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.GoodAux.zero
D 177-212 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.exists_aux
D 221-230 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.casesOn OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.key OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.mk OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.mk.noConfusion OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.n OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.noConfusion OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.rec OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.recOn OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.w OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.w_mem OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.w_mod OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.w_ne
D 234-235 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.z
D 237-239 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.coords
D 247-250 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.coords_left
D 257-259 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.z_ne
D 261-286 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.generates
D 288-315 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.expand
D 322-323 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.factor
D 325-331 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.coords_mul
D 335-341 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.factor_integral
D 344-354 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.factor_little
D 358-371 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.full_subadd
D 376-380 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.choose_place
D 382-431 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Expansion.transfer
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/Boundary/ChartBounds.lean`

```text
D 37-39 OAI.NumberTheory.Vojta.Geometry.Boundary.logv
D 42-45 OAI.NumberTheory.Vojta.Geometry.Boundary.logv_mul
D 47-49 OAI.NumberTheory.Vojta.Geometry.Boundary.logv_zpow
D 51-55 OAI.NumberTheory.Vojta.Geometry.Boundary.logv_prod
D 57-57 OAI.NumberTheory.Vojta.Geometry.Boundary.hasMean_logv
D 60-69 OAI.NumberTheory.Vojta.Geometry.Boundary.hasMean_pos_logv
D 71-73 OAI.NumberTheory.Vojta.Geometry.Boundary.hasMean_neg_logv
D 75-82 OAI.NumberTheory.Vojta.Geometry.Boundary.hasMean_abs_logv
D 85-88 OAI.NumberTheory.Vojta.Geometry.Boundary.isIntegral_iff
D 90-91 OAI.NumberTheory.Vojta.Geometry.Boundary.exists_int
D 93-95 OAI.NumberTheory.Vojta.Geometry.Boundary.logv_intCast
D 97-104 OAI.NumberTheory.Vojta.Geometry.Boundary.logv_inf_nonneg
D 106-112 OAI.NumberTheory.Vojta.Geometry.Boundary.abs_le_exp_height
D 116-116 OAI.NumberTheory.Vojta.Geometry.Boundary.step
D 118-119 OAI.NumberTheory.Vojta.Geometry.Boundary.step_pos
D 122-122 OAI.NumberTheory.Vojta.Geometry.Boundary.ord
D 124-131 OAI.NumberTheory.Vojta.Geometry.Boundary.logv_fin
D 133-134 OAI.NumberTheory.Vojta.Geometry.Boundary.prime_ne_zero
D 136-147 OAI.NumberTheory.Vojta.Geometry.Boundary.logv_prime
D 150-180 OAI.NumberTheory.Vojta.Geometry.Boundary.exists_prescribed
D 182-199 OAI.NumberTheory.Vojta.Geometry.Boundary.exists_den
D 206-210 OAI.NumberTheory.Vojta.Geometry.Boundary.light_choice
D 212-214 OAI.NumberTheory.Vojta.Geometry.Boundary.hasMean_sum_abs_logv
D 216-221 OAI.NumberTheory.Vojta.Geometry.Boundary.light_charge
D 223-227 OAI.NumberTheory.Vojta.Geometry.Boundary.full
D 229-231 OAI.NumberTheory.Vojta.Geometry.Boundary.full_nonneg
D 233-236 OAI.NumberTheory.Vojta.Geometry.Boundary.full_le
D 239-241 OAI.NumberTheory.Vojta.Geometry.Boundary.light_full
D 243-249 OAI.NumberTheory.Vojta.Geometry.Boundary.mean_full_le
D 255-258 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.H OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.casesOn OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.mk OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.mk.noConfusion OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.noConfusion OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.rec OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.recOn OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.tends OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.u
D 264-264 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.l
D 265-266 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.K
D 268-268 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.instFieldK
D 269-269 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.instCharZeroK
D 272-272 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.q
D 276-276 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.q_surjective
D 278-278 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.q_eq
D 280-282 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.q_ne_zero
D 284-288 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.q_zpow
D 290-291 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.nonneg
D 293-298 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.eventually_le
D 301-304 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.big_bound
D 306-307 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.little_bound
D 309-309 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.Moderate
D 311-318 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.moderate_of_bound
D 320-324 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.moderate_of_le
D 327-328 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.moderate_one
D 330-332 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.Moderate.mul
D 334-341 OAI.NumberTheory.Vojta.Geometry.Boundary.Scale.Moderate.zpow
D 354-354 OAI.NumberTheory.Vojta.Geometry.Boundary.ld
D 356-357 OAI.NumberTheory.Vojta.Geometry.Boundary.jac
D 359-363 OAI.NumberTheory.Vojta.Geometry.Boundary.ne_zero_of_jac
D 368-378 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.D OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.base OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.casesOn OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.generates OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.j OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.j_ne OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.jacobian OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.mk OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.mk.noConfusion OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.moderate OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.noConfusion OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.rec OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.recOn OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.y
D 384-385 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.ground
D 387-387 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.y_mem
D 389-389 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.jac_ne
D 391-391 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.y_ne
D 393-393 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.values
D 395-395 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Integral
D 398-400 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.gain
D 402-406 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Bound
D 410-412 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.eventually_ne
D 414-415 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.light_gain_full
D 417-420 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.light_gain_charge
D 422-423 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.total
D 426-427 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.total_big
D 429-436 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.height_le_total
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/Boundary/IntegralBound.lean`

```text
D 35-36 OAI.NumberTheory.Vojta.Geometry.Boundary.diffMatrix
D 40-45 OAI.NumberTheory.Vojta.Geometry.Boundary.det_diffMatrix
D 47-49 OAI.NumberTheory.Vojta.Geometry.Boundary.det_diffMatrix_ne
D 51-59 OAI.NumberTheory.Vojta.Geometry.Boundary.independent
D 66-75 OAI.NumberTheory.Vojta.Geometry.Boundary.chain_rule
D 80-87 OAI.NumberTheory.Vojta.Geometry.Boundary.chain_step
D 90-106 OAI.NumberTheory.Vojta.Geometry.Boundary.eval_clearedJac
D 117-117 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.x
D 119-119 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.specialize
D 121-126 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.q_specialize
D 128-132 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.specializes_ne
D 134-138 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.cast_eval
D 143-181 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.presentation
D 187-204 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.local_identity
D 207-243 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.bound_integral
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/Boundary/LogarithmicJacobian.lean`

```text
D 14-20 OAI.NumberTheory.Vojta.Geometry.Boundary.charge
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/Boundary/TruncatedCosts.lean`

```text
D 33-52 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Denominator.expand
D 57-63 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Denominator.right
D 65-66 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Denominator.own
D 68-71 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Denominator.left
D 73-79 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Denominator.pair
D 82-110 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Denominator.choice
D 116-140 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.bound_full
D 149-169 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Truncate.shift
D 178-178 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Truncate.mass
D 180-180 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Truncate.mass_nonneg
D 182-184 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Truncate.full_mass
D 186-186 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Truncate.k
D 188-191 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Truncate.fee
D 193-200 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Truncate.fee_nonneg
D 203-212 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Truncate.fee_le_full
D 214-225 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Truncate.fee_le_charge_add
D 228-240 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Truncate.exists_shift
D 245-251 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Truncate.expand
D 254-281 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Truncate.choice
D 284-294 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.Truncate.auxiliary
D 301-332 OAI.NumberTheory.Vojta.Geometry.Boundary.Menu.bound_charge
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/Jacobian/AmbientBound.lean`

```text
E 17-17 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient._aux_OAI_NumberTheory_Vojta_Geometry_Jacobian_AmbientBound___macroRules__private_OAI_NumberTheory_Vojta_Geometry_Jacobian_AmbientBound_0_OAI_NumberTheory_Vojta_Geometry_Jacobian_Ambient_termσ_1 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.termσ
D 21-23 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.E
D 25-26 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.pts
D 29-30 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.cost
D 32-35 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.zEval
D 37-41 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.red_ne
D 43-51 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.eventually_basePoly_ne
D 53-56 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.waeval_rename
D 58-63 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.rename_basePoly
D 65-66 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.index
D 70-89 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.rename_cost
E 92-92 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient._aux_OAI_NumberTheory_Vojta_Geometry_Jacobian_AmbientBound___macroRules__private_OAI_NumberTheory_Vojta_Geometry_Jacobian_AmbientBound_0_OAI_NumberTheory_Vojta_Geometry_Jacobian_Ambient_termJ_1 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.termJ
E 93-93 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient._aux_OAI_NumberTheory_Vojta_Geometry_Jacobian_AmbientBound___macroRules__private_OAI_NumberTheory_Vojta_Geometry_Jacobian_AmbientBound_0_OAI_NumberTheory_Vojta_Geometry_Jacobian_Ambient_termE_1 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.termE
D 95-96 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.other
D 98-99 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.allJ
D 102-103 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.q
D 105-107 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.others
E 112-112 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient._aux_OAI_NumberTheory_Vojta_Geometry_Jacobian_AmbientBound___macroRules__private_OAI_NumberTheory_Vojta_Geometry_Jacobian_AmbientBound_0_OAI_NumberTheory_Vojta_Geometry_Jacobian_Ambient_termK_1 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient._aux_OAI_NumberTheory_Vojta_Geometry_Jacobian_AmbientBound___unexpand_ZMod_1 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.termK
E 113-113 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient._aux_OAI_NumberTheory_Vojta_Geometry_Jacobian_AmbientBound___macroRules__private_OAI_NumberTheory_Vojta_Geometry_Jacobian_AmbientBound_0_OAI_NumberTheory_Vojta_Geometry_Jacobian_Ambient_termS_1 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.termS
E 114-114 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient._aux_OAI_NumberTheory_Vojta_Geometry_Jacobian_AmbientBound___macroRules__private_OAI_NumberTheory_Vojta_Geometry_Jacobian_AmbientBound_0_OAI_NumberTheory_Vojta_Geometry_Jacobian_Ambient_termP_1 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient._aux_OAI_NumberTheory_Vojta_Geometry_Jacobian_AmbientBound___unexpand_OAI_NumberTheory_ABC_Witt_WP_1 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.termP
D 117-145 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.uncorrected
D 148-182 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.witness
D 186-188 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.eventually_deg
D 191-220 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.supply
D 228-265 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.account
D 267-311 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.bound
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/Jacobian/DigitScales.lean`

```text
D 28-33 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.K OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.K_nn OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.casesOn OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.mk OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.mk.noConfusion OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.noConfusion OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.q OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.rec OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.recOn
D 38-40 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.price
D 42-55 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.bound OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.casesOn OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.floor OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.mk OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.nn OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.q_bound OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.q_ne OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.rec OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.recOn OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.saved OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.small OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.width OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.width_budget OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.width_deg
D 57-72 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Covered
D 76-82 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Obstruction
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/Jacobian/ExceptionalPolynomial.lean`

```text
D 21-40 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.exists_integer_block
D 42-63 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.exceptional
D 65-79 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.shift_integer_rename
D 83-128 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.project
D 130-138 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Sample OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Sample.T OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Sample.casesOn OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Sample.deg OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Sample.mem OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Sample.mk OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Sample.mk.noConfusion OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Sample.ne OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Sample.noConfusion OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Sample.p OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Sample.prime OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Sample.rec OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Sample.recOn OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Sample.Ψ
D 142-146 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.curry_ev
D 148-152 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.curry_fr
D 154-189 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.select
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/Jacobian/FiniteObstruction.lean`

```text
D 17-35 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.compare_L
D 37-38 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.instNonemptyRow
D 42-47 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Fits
D 49-73 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.fits
D 75-143 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.gives
D 145-152 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.separated
D 154-199 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.obstruction
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/Jacobian/IntegerBound.lean`

```text
D 20-24 OAI.NumberTheory.Vojta.Geometry.Jacobian.integerJacobianBound
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/Jacobian/IntegerCriterion.lean`

```text
D 13-18 OAI.NumberTheory.Vojta.Geometry.Jacobian.clearedJacobian
D 20-50 OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerJacobianBound
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/Jacobian/IntegerProbes.lean`

```text
D 19-20 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.J
D 26-26 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.L
D 28-28 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Row
D 30-33 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.S
D 39-40 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.scale
D 42-47 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.scale_le_norm
D 49-71 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.after_shrink
D 73-81 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.scale_coeff_le
D 83-92 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.norm_translate_le
D 99-99 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.h_nn
D 101-106 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.log_le
D 108-118 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.scale_power
D 120-125 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.scale_monomial
D 127-149 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.arch_book
D 151-170 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.norm_S
D 173-183 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.dvd_S
D 186-189 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.inf_int
D 191-207 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.cost
D 211-217 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.light_select
D 219-220 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.J_le
D 222-225 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.three_J_le
D 227-229 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.three_J_le_nat
D 233-237 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.light_price
D 243-262 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.upper
D 264-281 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.saving
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/Jacobian/ObstructionBound.lean`

```text
D 25-25 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Axis
D 27-28 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.decode
D 30-31 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.value
D 33-37 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.decode_degree
D 39-81 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.digits
D 83-85 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.eval_plan
D 93-95 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.F
D 97-99 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.subst
D 101-104 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.eval_F
D 106-110 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.map_subst_var
D 112-126 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.subst_base
D 128-136 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.eval_increment
D 138-164 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.low_of_subst
D 168-182 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.combine
D 184-201 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.subst_bounds
D 209-216 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.L OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.c OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.c_le OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.c_nn OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.casesOn OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.hL OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.mk OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.mk.noConfusion OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.noConfusion OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.q OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.q_le OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.rec OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.recOn
D 222-225 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.plan
D 227-260 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.cover
D 266-271 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.budget_le
D 273-277 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.deg_le
D 279-295 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.price_le
D 299-341 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.charge_ge
D 343-380 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Scheme.finish
D 384-405 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.arithmeticObstruction
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/Jacobian/ObstructionCriterion.lean`

```text
D 15-19 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.charge
D 24-30 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Reps
D 32-51 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.ArithmeticObstruction
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/Jacobian/PowerSplitting.lean`

```text
D 18-63 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.normalize
D 65-109 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.pairing
D 113-128 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.pair_cast
D 130-136 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.move_base
D 140-164 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.encoded
D 166-226 OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.certificate
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/Jacobian/WittRetraction.lean`

```text
E 16-16 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient._aux_OAI_NumberTheory_Vojta_Geometry_Jacobian_WittRetraction___macroRules__private_OAI_NumberTheory_Vojta_Geometry_Jacobian_WittRetraction_0_OAI_NumberTheory_Vojta_Geometry_Jacobian_Ambient_termK_1 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient._aux_OAI_NumberTheory_Vojta_Geometry_Jacobian_WittRetraction___unexpand_ZMod_1 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.termK
E 17-17 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient._aux_OAI_NumberTheory_Vojta_Geometry_Jacobian_WittRetraction___macroRules__private_OAI_NumberTheory_Vojta_Geometry_Jacobian_WittRetraction_0_OAI_NumberTheory_Vojta_Geometry_Jacobian_Ambient_termP_1 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient._aux_OAI_NumberTheory_Vojta_Geometry_Jacobian_WittRetraction___unexpand_OAI_NumberTheory_ABC_Witt_WP_1 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.termP
D 19-27 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.jetIdeal
D 29-43 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.jet_test
D 47-48 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.wtNat
D 51-53 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.cast_wtNat
D 55-62 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.scale
D 64-68 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.cut
D 70-88 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.deg_cut
D 90-113 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.eval_cut
D 117-122 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.zmap
D 124-127 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.expandZ
D 129-132 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.deg_expandZ
D 134-138 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.low_expandZ
D 143-145 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.basePoly
D 147-149 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.basePoly_def
D 151-155 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.waeval_basePoly
D 157-160 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.deg_basePoly
D 162-177 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.exists_multiplier
D 179-226 OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.retract
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/JetCounting/BoxComparison.lean`

```text
D 16-16 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.pencil
D 18-18 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.box
D 24-25 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.one_le_pencil
D 27-28 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.one_le_prod_pencil
D 30-31 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.one_le_box
D 33-34 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.box_mono
D 36-37 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.box_mul
D 39-49 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.cost_le_box
D 51-58 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.box_le_cost
D 60-61 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.instFiniteSubtypeMemSubmoduleBox
D 63-64 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.pencil_fg
D 66-70 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.pencil_mul
D 72-91 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.concavity
D 93-109 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.concave_ratio
D 111-128 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.pencil_ratio
D 130-149 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.box_ratio_mul
D 151-159 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.box_ratio
D 161-163 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.box_mono_gens
D 165-167 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.cost_le_box_nat
D 169-199 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.box_compare
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/JetCounting/CoefficientSpaces.lean`

```text
D 20-46 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.path_one
D 50-76 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.path_many
D 78-109 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.glue
D 117-132 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.space
D 134-137 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.coeffsL
D 139-173 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.coeffsEquiv
D 175-176 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.instFiniteSubtypeMvPolynomialMemSubmoduleSpace
D 178-181 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.finrank_space
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/JetCounting/Deviation.lean`

```text
D 14-16 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.err
D 18-19 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.good
D 21-25 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Concentrated
D 27-32 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Concentration
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/JetCounting/DimensionEstimate.lean`

```text
D 19-21 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.dev_le_err
D 23-26 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.err_nonneg
D 30-31 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bump
D 35-62 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.move_maps
D 64-75 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.space_typical
D 79-101 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.ratio
D 103-103 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.reserve
D 105-154 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.atScale
D 157-179 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.of_concentration
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/JetCounting/ExponentialMoment.lean`

```text
D 27-30 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.hasSum_pair
D 32-44 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.hasSum_table
D 46-50 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Tilt
D 56-58 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Tilt.mono
D 60-71 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Tilt.pair
D 73-84 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Tilt.table
D 86-93 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Tilt.equiv
D 95-109 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Tilt.either
D 113-113 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Z
D 115-116 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.base_pos
D 118-118 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Z_pos
D 120-122 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.hasSum_Z
D 124-126 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Z_lo
D 128-131 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Z_hi
D 133-138 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.tilt_correction
D 140-162 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.tilt_slot
D 164-168 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Z_half
D 170-173 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.tilt_slack
D 177-177 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH
D 179-179 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.signRate
D 180-181 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.factor
D 183-186 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.signRate_le
D 188-195 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.signRate_sq
D 197-205 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.signRate_sum
D 209-210 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.factor_pos
D 212-224 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.factor_sum
D 226-226 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.rowBase
D 228-228 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.rowVal
D 230-243 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.tilt_signed
D 245-254 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.tilt_row
D 256-257 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.tableEquiv
D 259-266 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.row_as_val
D 268-284 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.tilt_exps
D 286-287 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.natEnergy
D 289-291 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.cast_natEnergy
D 293-293 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.total
D 295-295 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bound
D 297-304 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.tilt_total
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/JetCounting/LongJets.lean`

```text
D 9-9 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.long_jets'
D 11-11 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.long_jets
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/JetCounting/MonomialCosts.lean`

```text
D 16-17 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.cost_eq_pow
D 19-20 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.cost_eq_bot
D 22-27 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.instFiniteSubtypeMemSubmoduleCost
D 29-30 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.cost_zero
D 32-33 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.cost_one
D 35-41 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.cost_mono
D 49-51 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.gen_mem_cost
D 53-55 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.one_le_cost
D 57-58 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.one_mem_cost
D 60-62 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.algebraMap_mem_cost
D 64-73 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.cost_mul_le
D 75-77 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.mul_mem_cost
D 79-86 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.pow_mem_cost
D 88-98 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.prod_mem_cost
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/JetCounting/SimplexConcentration.lean`

```text
D 21-25 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.positive_fiber
D 27-46 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.condition
D 50-57 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.proj
D 59-79 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.moment_grid
D 83-94 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.charge
D 96-114 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.charge_err
D 116-134 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.concentrated_of_rate
D 138-145 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.grows
D 147-153 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.exists_theta
D 155-174 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.concentration
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/JetCounting/TypicalMonomials.lean`

```text
D 36-38 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.cost
D 40-41 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Exps
D 46-47 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.rowWt
D 49-51 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.shiftEn
D 55-57 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.dev
D 59-68 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Move OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Move.casesOn OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Move.coeff_mem OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Move.energy OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Move.inj OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Move.mk OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Move.rec OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Move.recOn
D 70-74 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Typical OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Typical.casesOn OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Typical.coeff_mem OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Typical.mk OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Typical.rec OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Typical.recOn OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Typical.wt
D 76-85 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale
D 87-92 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.LongJets
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/JetCounting/UniformConcentration.lean`

```text
D 19-30 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale'
D 32-37 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.LongJets'
D 39-49 OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.LongJets'.weaken
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/LogDifferential/Basic.lean`

Omitted.

### `vendor/OAI/NumberTheory/Vojta/Geometry/WittDifferential.lean`

```text
D 25-30 OAI.NumberTheory.Vojta.Geometry.WittDifferential.witt_mem
D 37-43 OAI.NumberTheory.Vojta.Geometry.WittDifferential.slot_mul_starts
D 45-76 OAI.NumberTheory.Vojta.Geometry.WittDifferential.symbol_aux
D 78-79 OAI.NumberTheory.Vojta.Geometry.WittDifferential.cut
D 81-102 OAI.NumberTheory.Vojta.Geometry.WittDifferential.symbol_cut
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/WittTransition/ChartModels.lean`

```text
D 27-29 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.jac
D 31-34 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.det_jac
D 37-41 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.map_jac
D 43-53 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.GoodChart
D 55-119 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.goodChart_spread
D 126-131 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.Clears
D 135-167 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.clears_of_gens
D 174-184 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.survives
D 186-189 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.integral
D 191-193 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.map_totalDegree_le
D 196-202 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.Model
D 206-257 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.models
D 259-283 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.goodCharts
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/WittTransition/ElementaryMatrices.lean`

```text
D 11-14 OAI.NumberTheory.Vojta.Geometry.Jacobian.map_transvection
D 16-22 OAI.NumberTheory.Vojta.Geometry.Jacobian.Elementary.map
D 24-64 OAI.NumberTheory.Vojta.Geometry.Jacobian.factor_spread
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/WittTransition/Filtration.lean`

```text
D 13-22 OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.add OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.casesOn OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.has OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.mk OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.mk.noConfusion OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.mul OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.neg OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.noConfusion OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.one OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.rec OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.recOn OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.weaken OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.zero
D 30-33 OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.pow
D 35-37 OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.sum
D 39-47 OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.prod
D 49-53 OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.powerProduct
D 55-62 OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.eval₂_of_degree
D 64-83 OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.poly
D 85-91 OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.poly_C
D 93-99 OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.poly_X
D 106-115 OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.single_rees
D 117-127 OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.rees
D 131-140 OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.witt_rees
D 144-149 OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.Allowance OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.Allowance.casesOn OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.Allowance.mk OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.Allowance.mk.noConfusion OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.Allowance.mono OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.Allowance.nn OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.Allowance.noConfusion OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.Allowance.rec OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.Allowance.recOn OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.Allowance.supadd OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.Allowance.val
D 151-152 OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.Allowance.nonneg
D 157-169 OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.witt_allowance
D 172-178 OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.witt_sum
D 182-212 OAI.NumberTheory.Vojta.Geometry.Jacobian.EnergyFiltration.witt
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/WittTransition/ImplicitCoordinates.lean`

```text
D 24-38 OAI.NumberTheory.Vojta.Geometry.Jacobian.combine
D 49-105 OAI.NumberTheory.Vojta.Geometry.Jacobian.residuals
D 116-147 OAI.NumberTheory.Vojta.Geometry.Jacobian.undo
D 156-199 OAI.NumberTheory.Vojta.Geometry.Jacobian.implicitWittTransition
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/WittTransition/ImplicitCriterion.lean`

```text
D 22-24 OAI.NumberTheory.Vojta.Geometry.Jacobian.PosPoly
D 29-33 OAI.NumberTheory.Vojta.Geometry.Jacobian.Elementary
D 35-37 OAI.NumberTheory.Vojta.Geometry.Jacobian.SmallMatrix
D 39-46 OAI.NumberTheory.Vojta.Geometry.Jacobian.AdmitsPath
D 48-49 OAI.NumberTheory.Vojta.Geometry.Jacobian.moveCost
D 51-87 OAI.NumberTheory.Vojta.Geometry.Jacobian.ImplicitWittTransition
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/WittTransition/JacobianPolynomial.lean`

```text
D 14-29 OAI.NumberTheory.Vojta.Geometry.Jacobian.ChartRep
D 31-35 OAI.NumberTheory.Vojta.Geometry.Jacobian.HasChartPoly
D 37-45 OAI.NumberTheory.Vojta.Geometry.Jacobian.RationalCertificate
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/WittTransition/RationalChart.lean`

```text
D 22-28 OAI.NumberTheory.Vojta.Geometry.Jacobian.decompose_weight
D 33-85 OAI.NumberTheory.Vojta.Geometry.Jacobian.present
D 87-145 OAI.NumberTheory.Vojta.Geometry.Jacobian.certificate
D 147-189 OAI.NumberTheory.Vojta.Geometry.Jacobian.rationalCertificate
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/WittTransition/SlotEnergy.lean`

```text
D 27-39 OAI.NumberTheory.Vojta.Geometry.Jacobian.capped
D 41-42 OAI.NumberTheory.Vojta.Geometry.Jacobian.shiftRate
D 44-73 OAI.NumberTheory.Vojta.Geometry.Jacobian.slot_residual
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/WittTransition/UnipotentSubstitution.lean`

```text
D 21-29 OAI.NumberTheory.Vojta.Geometry.Jacobian.costFil
D 31-40 OAI.NumberTheory.Vojta.Geometry.Jacobian.exps_induction
D 42-44 OAI.NumberTheory.Vojta.Geometry.Jacobian.monomial_succ
E 48-48 OAI.NumberTheory.Vojta.Geometry.Jacobian._aux_OAI_NumberTheory_Vojta_Geometry_WittTransition_UnipotentSubstitution___macroRules__private_OAI_NumberTheory_Vojta_Geometry_WittTransition_UnipotentSubstitution_0_OAI_NumberTheory_Vojta_Geometry_Jacobian_termF_1 OAI.NumberTheory.Vojta.Geometry.Jacobian._aux_OAI_NumberTheory_Vojta_Geometry_WittTransition_UnipotentSubstitution___unexpand_OAI_NumberTheory_Vojta_Geometry_Jacobian_EnergyFiltration_poly_1 OAI.NumberTheory.Vojta.Geometry.Jacobian.termF
D 50-56 OAI.NumberTheory.Vojta.Geometry.Jacobian.subst_monomial_cost
D 58-74 OAI.NumberTheory.Vojta.Geometry.Jacobian.subst_diff
D 76-96 OAI.NumberTheory.Vojta.Geometry.Jacobian.subst_injective
D 100-101 OAI.NumberTheory.Vojta.Geometry.Jacobian.price
D 103-106 OAI.NumberTheory.Vojta.Geometry.Jacobian.price_weight
D 108-109 OAI.NumberTheory.Vojta.Geometry.Jacobian.dev_nn
D 111-133 OAI.NumberTheory.Vojta.Geometry.Jacobian.move_nonlinear
D 137-139 OAI.NumberTheory.Vojta.Geometry.Jacobian.mix
D 141-145 OAI.NumberTheory.Vojta.Geometry.Jacobian.mix_mul
D 147-152 OAI.NumberTheory.Vojta.Geometry.Jacobian.mix_aeval
D 155-162 OAI.NumberTheory.Vojta.Geometry.Jacobian.mix_energy
D 166-167 OAI.NumberTheory.Vojta.Geometry.Jacobian.mix_one
D 169-175 OAI.NumberTheory.Vojta.Geometry.Jacobian.mix_injective
D 177-220 OAI.NumberTheory.Vojta.Geometry.Jacobian.move_shear
D 222-223 OAI.NumberTheory.Vojta.Geometry.Jacobian.zrow
D 226-228 OAI.NumberTheory.Vojta.Geometry.Jacobian.zrow_cast
D 232-248 OAI.NumberTheory.Vojta.Geometry.Jacobian.diag_monomial
D 250-304 OAI.NumberTheory.Vojta.Geometry.Jacobian.path_diag
D 306-318 OAI.NumberTheory.Vojta.Geometry.Jacobian.path_comp
D 320-343 OAI.NumberTheory.Vojta.Geometry.Jacobian.path_of_unitriangular
```

### `vendor/OAI/NumberTheory/Vojta/Geometry/WittTransition/UniversalIdentity.lean`

```text
D 25-31 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.int_eval
D 33-46 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.map_waeval
D 50-52 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.OnGraph
D 54-58 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.diff
D 60-81 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.map_diff
D 87-89 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.symbolic
D 91-92 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.symbolic_base
D 94-95 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.symbolic_slot
D 97-97 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.integral_X
D 99-101 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.symbolic_base_eval
D 103-110 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.symbolic_graph
D 112-116 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.symbolic_ext
D 124-133 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.diff_descend
D 135-142 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.diff_specialize
D 144-173 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.diff_universal
D 179-182 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.int_eval_map
D 184-186 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.equations
D 190-191 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.clift
D 193-194 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.Blift
D 196-197 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.Llift
D 201-226 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.jacobian
D 228-229 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.positive
D 233-301 OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition.path
```

### `vendor/OAI/RingTheory/AdditivePolynomial.lean`

```text
D 24-26 OAI.RingTheory.IsAdditivePolynomial
D 183-208 OAI.RingTheory.IsAdditivePolynomial.of_eval_add
```
