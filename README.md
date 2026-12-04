# de Bruijn's theorem (harmonic bricks)

Let a `d`-dimensional box with positive integer sides `A₁, …, A_d` be packed, with no space left over, by finitely many closed axis-parallel copies of a brick with positive integer sides `a₁, …, a_d`, where the copies may be rotated (permuted) relative to each other and have pairwise disjoint interiors. If the brick is harmonic (of any two sides, the larger is a multiple of the smaller), then the box is a multiple of the brick: there are positive integers `bᵢ` and a permutation `τ` with `aᵢbᵢ = A_{τ(i)}`. Only this direction is formalized, not the converse or de Bruijn's non-harmonic result.

**Source:** Wikipedia, "De Bruijn's theorem"; N. G. de Bruijn, "Filling boxes with bricks", *Amer. Math. Monthly* 76 (1969) 37–40.
**Status:** verified, Tier 3.

## What is checked

`Theorems/DeBruijnBrick/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.
The proof is carried out on `B.Statement` and transported to `A` via `Equiv.lean`.

## Proof

De Bruijn's character argument with real positions. For a set `S` of axes and `m > 0`, if every copy of the brick has some axis in `S` whose side is divisible by `m`, then some box side `A i` with `i ∈ S` is divisible by `m`: integrate `∏_{i∈S} exp(2πi xᵢ/m)` over the box and over the copies (the copies are a.e. disjoint, since closed boxes with disjoint interiors meet in hyperplane-null sets). Harmonicity then gives, for every brick side `aᵢ`, at most as many box sides not divisible by `aᵢ` as there are brick sides smaller than `aᵢ`. Hall's theorem turns these counting bounds into the permutation `τ`.

Main Mathlib lemmas: `MeasureTheory.integral_iUnion_ae`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.integral_fintype_prod_eq_prod`, `MeasureTheory.Measure.pi_hyperplane`, `integral_exp_mul_complex`, `Complex.exp_eq_one_iff`, `Finset.all_card_le_biUnion_card_iff_exists_injective`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
