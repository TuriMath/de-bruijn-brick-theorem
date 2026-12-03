import Mathlib

/-!
# de Bruijn's theorem (harmonic bricks) — statement A (Noether)

Source (issue TuriMath/de-bruijn-brick-theorem#1, quoting Wikipedia "De Bruijn's theorem";
N. G. de Bruijn, *Filling boxes with bricks*, Amer. Math. Monthly 76 (1969)):

> Suppose that a *d*-dimensional rectangular box […] has integer side lengths A₁ · A₂ · … · A_d and a
> brick has lengths a₁ · a₂ · … · a_d. If the sides of the brick can be multiplied by another set of
> integers bᵢ so that a₁b₁, a₂b₂, … a_db_d are a permutation of A₁, A₂, …, A_d, the box is called a
> *multiple* of the brick.
>
> […] each side of the brick is an integer multiple of the next smaller side. De Bruijn calls a brick
> with this property *harmonic*.
>
> De Bruijn's theorem states that, if a harmonic brick is packed into a box, then the box must be a
> multiple of the brick. […] Packings of a harmonic brick into a box may involve copies of the brick
> that are rotated with respect to each other.

Choices:
* Dimension `d : ℕ`; points are `Fin d → ℝ`. No hypothesis `1 ≤ d`: for `d = 0` the conclusion holds
  trivially (empty permutation), so dropping the hypothesis neither weakens nor changes the content.
* Side lengths `A a : Fin d → ℕ`, all positive ("integer side lengths" of a box/brick; the issue notes
  fix them as positive integers).
* "Harmonic": `∀ i j, a i ≤ a j → a i ∣ a j`. Sorting the sides, "each side is a multiple of the next
  smaller one" is equivalent to this pairwise form (divisibility is transitive; equal sides divide each
  other), and the pairwise form needs no sorting.
* The box is placed at the origin: `∏ᵢ [0, Aᵢ]`. Only side lengths matter (translation invariance), so
  this loses nothing.
* A packing is a finite family of `n` copies of the brick, indexed by `Fin n`. Copy `k` has a real
  corner `x k : Fin d → ℝ` and an orientation `σ k : Equiv.Perm (Fin d)`; it is the closed axis-parallel
  box `∏ᵢ [x k i, x k i + a (σ k i)]`, whose side lengths are a permutation of `a`. Different copies
  may have different `σ k` ("rotated with respect to each other").
* "Packed … no space left over": distinct copies have disjoint interiors (`interior` in the product
  topology), and the union of the copies is exactly the box.
* "Multiple": there is a permutation `τ` and positive integers `b i` with `a i * b i = A (τ i)`.
-/

namespace TuriMath.DeBruijnBrick.A

/-- The closed axis-parallel box with corner `x` and side length `s i` in direction `i`. -/
def boxAt {d : ℕ} (x : Fin d → ℝ) (s : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i => Set.Icc (x i) (x i + s i)

/-- A brick with sides `a` is harmonic: of any two sides, the larger is a multiple of the smaller. -/
def IsHarmonic {d : ℕ} (a : Fin d → ℕ) : Prop :=
  ∀ i j, a i ≤ a j → a i ∣ a j

/-- The box with sides `A` is a multiple of the brick with sides `a`: some positive integers `b`
make `a₁b₁, …, a_db_d` a permutation of `A₁, …, A_d`. -/
def IsMultiple {d : ℕ} (A a : Fin d → ℕ) : Prop :=
  ∃ τ : Equiv.Perm (Fin d), ∃ b : Fin d → ℕ, (∀ i, 0 < b i) ∧ ∀ i, a i * b i = A (τ i)

/-- `n` copies of the brick with sides `a`, copy `k` at corner `x k` and rotated by `σ k`, pack the box
`∏ᵢ [0, A i]`: their interiors are pairwise disjoint and their union is the box. -/
def Packs {d : ℕ} (A a : Fin d → ℕ) (n : ℕ) (x : Fin n → Fin d → ℝ)
    (σ : Fin n → Equiv.Perm (Fin d)) : Prop :=
  (∀ k l, k ≠ l →
      Disjoint (interior (boxAt (x k) fun i => (a (σ k i) : ℝ)))
        (interior (boxAt (x l) fun i => (a (σ l i) : ℝ)))) ∧
    (⋃ k, boxAt (x k) fun i => (a (σ k i) : ℝ)) = boxAt 0 fun i => (A i : ℝ)

/-- **de Bruijn's theorem (harmonic bricks).**
* "d-dimensional"                                   ↦ `d : ℕ`, points `Fin d → ℝ`
* "box … has integer side lengths A₁ … A_d"         ↦ `A : Fin d → ℕ`, `∀ i, 0 < A i`, box `boxAt 0 A`
* "a brick has lengths a₁ … a_d"                    ↦ `a : Fin d → ℕ`, `∀ i, 0 < a i`
* "harmonic: each side … multiple of the next smaller side" ↦ `IsHarmonic a`
* "packed into a box" (finitely many copies, no space left over) ↦ `n`, `x`, `σ`, `Packs A a n x σ`
* "copies … rotated with respect to each other"     ↦ each copy has its own `σ k : Equiv.Perm (Fin d)`
* "then the box must be a multiple of the brick"    ↦ `IsMultiple A a`
* "a₁b₁, …, a_db_d are a permutation of A₁, …, A_d" ↦ `∃ τ b, (∀ i, 0 < b i) ∧ ∀ i, a i * b i = A (τ i)` -/
def Statement : Prop :=
  ∀ (d : ℕ) (A a : Fin d → ℕ), (∀ i, 0 < A i) → (∀ i, 0 < a i) → IsHarmonic a →
    ∀ (n : ℕ) (x : Fin n → Fin d → ℝ) (σ : Fin n → Equiv.Perm (Fin d)),
      Packs A a n x σ → IsMultiple A a

/-! ## Sanity section

The hypotheses can all hold at once: the harmonic brick `1 × 2` packs the `2 × 2` box with two
upright copies; a second packing uses two rotated copies, so orientations `σ k ≠ 1` are exercised.
The source's example bricks are checked for `IsHarmonic`. -/

/-- The source's brick `1, 2, 6` is harmonic. -/
example : IsHarmonic (![1, 2, 6] : Fin 3 → ℕ) := by unfold IsHarmonic; decide

/-- The source's brick `1, 2, 4` is harmonic. -/
example : IsHarmonic (![1, 2, 4] : Fin 3 → ℕ) := by unfold IsHarmonic; decide

/-- The brick `2, 3` is not harmonic (the source's example where the hypothesis matters). -/
example : ¬ IsHarmonic (![2, 3] : Fin 2 → ℕ) := by unfold IsHarmonic; decide

/-- Order does not matter: `6, 1, 2` is harmonic too. -/
example : IsHarmonic (![6, 1, 2] : Fin 3 → ℕ) := by unfold IsHarmonic; decide

/-- The `2 × 2` box is a multiple of the `1 × 2` brick, as the theorem predicts. -/
example : IsMultiple (![2, 2] : Fin 2 → ℕ) ![1, 2] :=
  ⟨1, ![2, 1], by decide, by decide⟩

lemma interior_boxAt {d : ℕ} (x s : Fin d → ℝ) :
    interior (boxAt x s) = Set.pi Set.univ fun i => Set.Ioo (x i) (x i + s i) := by
  rw [boxAt, interior_pi_set Set.finite_univ]
  simp only [interior_Icc]

/-- All hypotheses hold together: two upright copies of the `1 × 2` brick, at corners `(0,0)` and
`(1,0)`, pack the `2 × 2` box. -/
example : (∀ i, 0 < (![2, 2] : Fin 2 → ℕ) i) ∧ (∀ i, 0 < (![1, 2] : Fin 2 → ℕ) i) ∧
    IsHarmonic (![1, 2] : Fin 2 → ℕ) ∧
    Packs ![2, 2] ![1, 2] 2 ![![0, 0], ![1, 0]] ![1, 1] := by
  refine ⟨by decide, by decide, by unfold IsHarmonic; decide, ?_, ?_⟩
  · intro k l hkl
    rw [interior_boxAt, interior_boxAt, Set.disjoint_left]
    intro y hk hl
    have hk0 := hk 0 (Set.mem_univ _)
    have hl0 := hl 0 (Set.mem_univ _)
    fin_cases k <;> fin_cases l <;> simp at hkl hk0 hl0 <;> linarith [hk0.1, hk0.2, hl0.1, hl0.2]
  · ext y
    simp only [Set.mem_iUnion, boxAt, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
      Fin.exists_fin_two, Fin.forall_fin_two]
    simp
    constructor
    · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩) <;> norm_num at * <;>
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      norm_num at *
      by_cases h : y 0 ≤ 1
      · left; exact ⟨⟨h1, h⟩, h3, h4⟩
      · right; exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩

/-- Rotated copies are allowed: two copies rotated by the swap `(0 1)` (each `2` wide and `1` tall),
at corners `(0,0)` and `(0,1)`, also pack the `2 × 2` box. -/
example : Packs ![2, 2] ![1, 2] 2 ![![0, 0], ![0, 1]] ![Equiv.swap 0 1, Equiv.swap 0 1] := by
  refine ⟨?_, ?_⟩
  · intro k l hkl
    rw [interior_boxAt, interior_boxAt, Set.disjoint_left]
    intro y hk hl
    have hk1 := hk 1 (Set.mem_univ _)
    have hl1 := hl 1 (Set.mem_univ _)
    fin_cases k <;> fin_cases l <;> simp at hkl hk1 hl1 <;> linarith [hk1.1, hk1.2, hl1.1, hl1.2]
  · ext y
    simp only [Set.mem_iUnion, boxAt, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
      Fin.exists_fin_two, Fin.forall_fin_two]
    simp
    constructor
    · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩) <;> norm_num at * <;>
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      norm_num at *
      by_cases h : y 1 ≤ 1
      · left; exact ⟨⟨h1, h2⟩, h3, h⟩
      · right; exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩

end TuriMath.DeBruijnBrick.A
