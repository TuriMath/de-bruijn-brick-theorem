import Mathlib

/-!
# de Bruijn's theorem (harmonic bricks), statement B (Gauss)

Elementary phrasing. Side lengths are natural numbers; the geometry is in `ℝ^d`
written as `Fin d → ℝ`, and every box is a plain product of closed intervals.

Mapping from the source quote to the Lean below, one line each:

* "a *d*-dimensional rectangular box … has integer side lengths A₁ … A_d"
  ↦ `A : Fin d → ℕ` with `∀ i, 0 < A i`; the box is `box A = ∏ᵢ [0, A i]`
  (placed at the origin: a packing can be translated, so the position is no loss).
* "a brick has lengths a₁ … a_d" ↦ `a : Fin d → ℕ` with `∀ i, 0 < a i`.
* "each side of the brick is an integer multiple of the next smaller side" (harmonic)
  ↦ `Harmonic a : ∀ i j, a i ≤ a j → a i ∣ a j`. For positive sides this is the same as
  "sorted increasingly, each side divides the next": consecutive sorted sides are `≤`,
  and conversely divisibility chains along the sorted list by transitivity (ties divide).
* "a harmonic brick is packed into a box" (no space left over, copies may be rotated)
  ↦ finitely many copies `k : Fin n`; copy `k` sits at corner `pos k : Fin d → ℝ` and is
  rotated by `σ k : Equiv.Perm (Fin d)`, so its side along axis `i` is `a (σ k i)`;
  it occupies `piece a pos σ k = ∏ᵢ [pos k i, pos k i + a (σ k i)]`.
  "no space left over": `⋃ k, piece … k = box A`.
  Non-overlap: for `k ≠ l` the open boxes `∏ᵢ (pos k i, pos k i + a (σ k i))` are disjoint
  (these open boxes are the interiors of the closed pieces).
* "the box must be a multiple of the brick" ↦ `Multiple a A`: there is a permutation `τ`
  with `a i ∣ A (τ i)` for every `i`, i.e. integers `b i` with `a i * b i = A (τ i)`,
  so `a₁b₁, …, a_d b_d` is a permutation of `A₁, …, A_d`.

The dimension `d` is any natural number; `d = 0` is the trivial case (the conclusion
holds vacuously with `τ = 1`), so allowing it does not weaken anything.
-/

namespace TuriMath.DeBruijnBrick.B

/-- Harmonic brick: whenever one side is at most another, it divides it. -/
def Harmonic {d : ℕ} (a : Fin d → ℕ) : Prop :=
  ∀ i j, a i ≤ a j → a i ∣ a j

/-- The box `∏ᵢ [0, A i]` in `ℝ^d`. -/
def box {d : ℕ} (A : Fin d → ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i => Set.Icc (0 : ℝ) (A i)

/-- Copy `k` of the brick `a`: corner `pos k`, side `a (σ k i)` along axis `i` (closed). -/
def piece {d n : ℕ} (a : Fin d → ℕ) (pos : Fin n → Fin d → ℝ)
    (σ : Fin n → Equiv.Perm (Fin d)) (k : Fin n) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i => Set.Icc (pos k i) (pos k i + (a (σ k i) : ℝ))

/-- The open box inside copy `k` (its interior). -/
def openPiece {d n : ℕ} (a : Fin d → ℕ) (pos : Fin n → Fin d → ℝ)
    (σ : Fin n → Equiv.Perm (Fin d)) (k : Fin n) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i => Set.Ioo (pos k i) (pos k i + (a (σ k i) : ℝ))

/-- Box `A` is a multiple of brick `a`: after permuting the box sides, each brick side
divides the matching box side. -/
def Multiple {d : ℕ} (a A : Fin d → ℕ) : Prop :=
  ∃ τ : Equiv.Perm (Fin d), ∀ i, a i ∣ A (τ i)

/-- **de Bruijn's theorem.** If a harmonic brick packs a box (copies possibly rotated,
no gaps, no overlaps), then the box is a multiple of the brick. -/
def Statement : Prop :=
  ∀ (d : ℕ) (a A : Fin d → ℕ), (∀ i, 0 < a i) → (∀ i, 0 < A i) → Harmonic a →
    ∀ (n : ℕ) (pos : Fin n → Fin d → ℝ) (σ : Fin n → Equiv.Perm (Fin d)),
      (⋃ k, piece a pos σ k) = box A →
      (∀ k l, k ≠ l → Disjoint (openPiece a pos σ k) (openPiece a pos σ l)) →
      Multiple a A

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- One copy of a brick fills the box equal to it (any dimension, any brick). -/
example (d : ℕ) (a : Fin d → ℕ) :
    (⋃ k, piece a (fun _ _ => 0) (fun _ : Fin 1 => 1) k) = box a ∧
    (∀ k l : Fin 1, k ≠ l →
      Disjoint (openPiece a (fun _ _ => 0) (fun _ => 1) k)
        (openPiece a (fun _ _ => 0) (fun _ => 1) l)) := by
  refine ⟨?_, fun k l h => absurd (Subsingleton.elim k l) h⟩
  ext x; simp [piece, box]

/-- A genuine two-copy packing in `d = 1`: two unit segments `[0,1] ∪ [1,2]` fill `[0,2]`, and their interiors are disjoint. -/
example :
    (⋃ k, piece (fun _ : Fin 1 => 1) (fun k _ => (k : ℝ)) (fun _ : Fin 2 => 1) k)
        = box (fun _ : Fin 1 => 2) ∧
    (∀ k l : Fin 2, k ≠ l →
      Disjoint (openPiece (fun _ : Fin 1 => 1) (fun k _ => (k : ℝ)) (fun _ => 1) k)
        (openPiece (fun _ : Fin 1 => 1) (fun k _ => (k : ℝ)) (fun _ => 1) l)) := by
  constructor
  · ext x
    simp only [piece, box, Set.mem_iUnion, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc, Fin.forall_fin_one, Fin.exists_fin_two]
    norm_num
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> constructor <;> linarith
    · rintro ⟨h0, h2⟩
      rcases le_total (x 0) 1 with h | h
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨h, by linarith⟩
  · intro k l hkl
    rw [Set.disjoint_left]
    intro x hk hl
    simp only [openPiece, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      Fin.forall_fin_one] at hk hl
    fin_cases k <;> fin_cases l <;> simp at hkl <;> norm_num at hk hl <;> linarith [hk.1, hk.2, hl.1, hl.2]

/-- A packing that uses rotation: the `1 × 2` brick fills the `3 × 2` box with one copy
standing (`[0,1] × [0,2]`) and two copies laid flat by `σ = swap 0 1`
(`[1,3] × [0,1]` and `[1,3] × [1,2]`). -/
example :
    let a : Fin 2 → ℕ := ![1, 2]
    let pos : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![1, 1]]
    let σ : Fin 3 → Equiv.Perm (Fin 2) := ![1, Equiv.swap 0 1, Equiv.swap 0 1]
    (⋃ k, piece a pos σ k) = box ![3, 2] ∧
    (∀ k l, k ≠ l → Disjoint (openPiece a pos σ k) (openPiece a pos σ l)) := by
  intro a pos σ
  constructor
  · ext x
    simp only [piece, box, Set.mem_iUnion, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc, Fin.forall_fin_two, Fin.exists_fin_succ, a, pos, σ]
    simp
    norm_num
    constructor
    · rintro (h | h | h) <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
    · rintro ⟨⟨h0, h1⟩, h2, h3⟩
      rcases le_total (x 0) 1 with h | h
      · exact Or.inl ⟨⟨h0, h⟩, h2, h3⟩
      · rcases le_total (x 1) 1 with h' | h'
        · exact Or.inr (Or.inl ⟨⟨h, by linarith⟩, h2, h'⟩)
        · exact Or.inr (Or.inr ⟨⟨h, by linarith⟩, h', h3⟩)
  · intro k l hkl
    rw [Set.disjoint_left]
    intro x hk hl
    simp only [openPiece, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      Fin.forall_fin_two] at hk hl
    fin_cases k <;> fin_cases l <;> simp [a, pos, σ] at hkl hk hl <;> norm_num at hk hl <;>
      linarith [hk.1.1, hk.1.2, hk.2.1, hk.2.2, hl.1.1, hl.1.2, hl.2.1, hl.2.2]

/-- Positivity and harmonicity hold together, e.g. for the brick `1, 2, 6`. -/
example : (∀ i, 0 < ![1, 2, 6] i) ∧ Harmonic ![1, 2, 6] := by
  exact ⟨by decide, by unfold Harmonic; decide⟩

/-! ## Concrete checks against the source -/

/-- The `1 × 2 × 6` brick (sides given out of order) is harmonic. -/
example : Harmonic ![6, 1, 2] := by unfold Harmonic; decide

/-- The `1 × 2 × 4` brick is harmonic. -/
example : Harmonic ![1, 2, 4] := by unfold Harmonic; decide

/-- The `2 × 3` brick is not harmonic (2 does not divide 3). -/
example : ¬ Harmonic ![2, 3] := by unfold Harmonic; decide

/-- `6 × 6 × 6` is not a multiple of `1 × 2 × 4` (no side is a multiple of 4), matching the
source: that box cannot be packed by those bricks. -/
example : ¬ Multiple ![1, 2, 4] ![6, 6, 6] := by unfold Multiple; decide

/-- `5 × 6` is not a multiple of `2 × 3`: the source's packing of it by `2 × 3` bricks shows
the harmonic hypothesis is needed. -/
example : ¬ Multiple ![2, 3] ![5, 6] := by unfold Multiple; decide

/-- `3 × 12 × 4` is a multiple of `1 × 2 × 6` (one side a multiple of 6, another even). -/
example : Multiple ![1, 2, 6] ![3, 12, 4] := by unfold Multiple; decide

/-- `3 × 12 × 5` is not: after 12 takes the 6, neither 3 nor 5 is even. -/
example : ¬ Multiple ![1, 2, 6] ![3, 12, 5] := by unfold Multiple; decide

end TuriMath.DeBruijnBrick.B
