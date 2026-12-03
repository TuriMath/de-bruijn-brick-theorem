import Theorems.DeBruijnBrick.A
import Theorems.DeBruijnBrick.B

/-!
# de Bruijn's theorem: statements A and B agree (Euler)

Dictionary: `A.IsHarmonic = B.Harmonic` (same pairwise divisibility); `A.boxAt 0 A = B.box A`;
`A.boxAt (x k) _` is `B.piece`, its `interior` is `B.openPiece`; `A.IsMultiple A a`
(`a i * b i = A (τ i)`, `b i > 0`) is `B.Multiple a A` (`a i ∣ A (τ i)`), the positive `b i`
coming from `0 < A (τ i)`. Each direction takes the other statement as hypothesis and applies it.
-/

namespace TuriMath.DeBruijnBrick

lemma box_eq {d : ℕ} (A₀ : Fin d → ℕ) :
    DeBruijnBrick.A.boxAt 0 (fun i => (A₀ i : ℝ)) = B.box A₀ := by
  ext y; simp [DeBruijnBrick.A.boxAt, B.box]

lemma interior_eq {d n : ℕ} (a : Fin d → ℕ) (x : Fin n → Fin d → ℝ)
    (σ : Fin n → Equiv.Perm (Fin d)) (k : Fin n) :
    interior (DeBruijnBrick.A.boxAt (x k) fun i => (a (σ k i) : ℝ)) = B.openPiece a x σ k := by
  rw [DeBruijnBrick.A.interior_boxAt]; rfl

lemma piece_eq {d n : ℕ} (a : Fin d → ℕ) (x : Fin n → Fin d → ℝ)
    (σ : Fin n → Equiv.Perm (Fin d)) (k : Fin n) :
    (DeBruijnBrick.A.boxAt (x k) fun i => (a (σ k i) : ℝ)) = B.piece a x σ k := rfl

lemma packs_iff {d n : ℕ} (A₀ a : Fin d → ℕ) (x : Fin n → Fin d → ℝ)
    (σ : Fin n → Equiv.Perm (Fin d)) :
    DeBruijnBrick.A.Packs A₀ a n x σ ↔
      ((⋃ k, B.piece a x σ k) = B.box A₀ ∧
        ∀ k l, k ≠ l → Disjoint (B.openPiece a x σ k) (B.openPiece a x σ l)) := by
  unfold DeBruijnBrick.A.Packs
  simp only [interior_eq, box_eq]
  exact and_comm

lemma multiple_iff {d : ℕ} (A₀ a : Fin d → ℕ) (hA : ∀ i, 0 < A₀ i) :
    DeBruijnBrick.A.IsMultiple A₀ a ↔ B.Multiple a A₀ := by
  constructor
  · rintro ⟨τ, b, -, hb⟩
    exact ⟨τ, fun i => ⟨b i, (hb i).symm⟩⟩
  · rintro ⟨τ, h⟩
    refine ⟨τ, fun i => (h i).choose, fun i => ?_, fun i => (h i).choose_spec.symm⟩
    have := (h i).choose_spec
    have hp := hA (τ i)
    rcases Nat.eq_zero_or_pos (h i).choose with h0 | h0
    · rw [h0] at this; omega
    · exact h0

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro h d a A₀ ha hA hh n pos σ hU hD
    have hp : DeBruijnBrick.A.Packs A₀ a n pos σ := (packs_iff A₀ a pos σ).2 ⟨hU, hD⟩
    exact (multiple_iff A₀ a hA).1 (h d A₀ a hA ha hh n pos σ hp)
  · intro h d A₀ a hA ha hh n x σ hp
    obtain ⟨hU, hD⟩ := (packs_iff A₀ a x σ).1 hp
    exact (multiple_iff A₀ a hA).2 (h d a A₀ ha hA hh n x σ hU hD)

end TuriMath.DeBruijnBrick
