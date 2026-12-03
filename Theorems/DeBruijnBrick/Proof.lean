import Theorems.DeBruijnBrick.A
import Theorems.DeBruijnBrick.B
import Theorems.DeBruijnBrick.Equiv

/-!
# de Bruijn's theorem (harmonic bricks): proof (Euler)

Plan (de Bruijn's character argument, with real positions).
* `key`: for a set `S` of axes and `m > 0`, if every copy of the brick has some axis `i ∈ S` whose side
  is divisible by `m`, then some box side `A i` with `i ∈ S` is divisible by `m`.  Proof: integrate
  `∏_{i∈S} exp(2πi x_i/m)` over the box and over the copies.
* `multiple_of_bad`: from the counting bounds for every brick side, Hall's theorem gives the matching.
-/

open MeasureTheory Finset

namespace TuriMath.DeBruijnBrick

/-! ### Combinatorial part -/

lemma multiple_of_bad {d : ℕ} (a A : Fin d → ℕ)
    (hbad : ∀ i, (univ.filter (fun l => ¬ a i ∣ A l)).card ≤
      (univ.filter (fun j => a j < a i)).card) : B.Multiple a A := by
  classical
  let t : Fin d → Finset (Fin d) := fun i => univ.filter (fun l => a i ∣ A l)
  have hall : ∀ s : Finset (Fin d), s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨i0, hi0, hmin⟩ := s.exists_min_image a hne
    have h1 : t i0 ⊆ s.biUnion t := Finset.subset_biUnion_of_mem t hi0
    have h2 : s ⊆ univ.filter (fun j => a i0 ≤ a j) := by
      intro j hj; simpa using hmin j hj
    have e1 : (t i0).card + (univ.filter fun l => ¬ a i0 ∣ A l).card = (univ : Finset (Fin d)).card :=
      Finset.card_filter_add_card_filter_not _
    have e2 : (univ.filter fun j => a j < a i0).card + (univ.filter fun j => ¬ a j < a i0).card
        = (univ : Finset (Fin d)).card := Finset.card_filter_add_card_filter_not _
    have e3 : (univ.filter (fun j => ¬ a j < a i0)) = univ.filter (fun j => a i0 ≤ a j) := by
      ext j; simp
    have := hbad i0
    have h3 := Finset.card_le_card h2
    have h4 := Finset.card_le_card h1
    rw [e3] at e2
    omega
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hb : Function.Bijective f := Finite.injective_iff_bijective.1 hf
  exact ⟨Equiv.ofBijective f hb, fun i => by simpa [t] using hft i⟩


/-! ### Analytic part -/

lemma piece_aedisjoint {d n : ℕ} (a : Fin d → ℕ) (ha : ∀ i, 0 < a i)
    (pos : Fin n → Fin d → ℝ) (σ : Fin n → Equiv.Perm (Fin d))
    (hD : ∀ k l, k ≠ l → Disjoint (B.openPiece a pos σ k) (B.openPiece a pos σ l))
    {k l : Fin n} (hkl : k ≠ l) :
    AEDisjoint (volume : Measure (Fin d → ℝ)) (B.piece a pos σ k) (B.piece a pos σ l) := by
  have hd := hD k l hkl
  have : ∃ i, Disjoint (Set.Ioo (pos k i) (pos k i + (a (σ k i) : ℝ)))
      (Set.Ioo (pos l i) (pos l i + (a (σ l i) : ℝ))) := by
    by_contra hcon
    push Not at hcon
    simp only [Set.not_disjoint_iff] at hcon
    choose y hy1 hy2 using hcon
    have m1 : y ∈ B.openPiece a pos σ k := fun i _ => hy1 i
    have m2 : y ∈ B.openPiece a pos σ l := fun i _ => hy2 i
    exact Set.disjoint_left.1 hd m1 m2
  obtain ⟨i, hi⟩ := this
  rw [Set.Ioo_disjoint_Ioo] at hi
  have hk : (0 : ℝ) < a (σ k i) := by exact_mod_cast ha _
  have hl : (0 : ℝ) < a (σ l i) := by exact_mod_cast ha _
  have hsub : B.piece a pos σ k ∩ B.piece a pos σ l ⊆
      {x : Fin d → ℝ | x i = pos l i} ∪ {x : Fin d → ℝ | x i = pos k i} := by
    rintro x ⟨hx1, hx2⟩
    have h1 := hx1 i (Set.mem_univ _)
    have h2 := hx2 i (Set.mem_univ _)
    simp only [Set.mem_Icc] at h1 h2
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases min_le_iff.1 hi with h | h
    · rcases le_max_iff.1 h with h' | h'
      · exfalso; linarith [h1.1, h1.2]
      · left; linarith [h1.1, h1.2, h2.1, h2.2]
    · rcases le_max_iff.1 h with h' | h'
      · right; linarith [h1.1, h1.2, h2.1, h2.2]
      · exfalso; linarith [h2.1, h2.2]
  have n1 : (volume : Measure (Fin d → ℝ)) {x : Fin d → ℝ | x i = pos l i} = 0 :=
    Measure.pi_hyperplane (fun _ : Fin d => (volume : Measure ℝ)) i (pos l i)
  have n2 : (volume : Measure (Fin d → ℝ)) {x : Fin d → ℝ | x i = pos k i} = 0 :=
    Measure.pi_hyperplane (fun _ : Fin d => (volume : Measure ℝ)) i (pos k i)
  exact measure_mono_null hsub (measure_union_null n1 n2)


lemma setIntegral_pi_prod {d : ℕ} (g : Fin d → ℝ → ℂ) (p q : Fin d → ℝ) :
    ∫ x in Set.pi Set.univ (fun i => Set.Icc (p i) (q i)), ∏ i, g i (x i)
      = ∏ i, ∫ t in Set.Icc (p i) (q i), g i t := by
  rw [volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (fun i t => g i t)

lemma integral_Icc_cexp (c : ℂ) (hc : c ≠ 0) {p q : ℝ} (h : p ≤ q) :
    ∫ t in Set.Icc p q, Complex.exp (c * t)
      = (Complex.exp (c * q) - Complex.exp (c * p)) / c := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
  exact integral_exp_mul_complex hc

lemma key {d n : ℕ} (a A : Fin d → ℕ) (ha : ∀ i, 0 < a i) (hA : ∀ i, 0 < A i)
    (pos : Fin n → Fin d → ℝ) (σ : Fin n → Equiv.Perm (Fin d))
    (hU : (⋃ k, B.piece a pos σ k) = B.box A)
    (hD : ∀ k l, k ≠ l → Disjoint (B.openPiece a pos σ k) (B.openPiece a pos σ l))
    (S : Finset (Fin d)) (m : ℕ) (hm : 0 < m)
    (hS : ∀ k, ∃ i ∈ S, m ∣ a (σ k i)) : ∃ i ∈ S, m ∣ A i := by
  classical
  by_contra hcon
  push Not at hcon
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  set c : ℂ := 2 * Real.pi * Complex.I / m with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef]; exact div_ne_zero (by simp [Real.pi_ne_zero]) hm'
  let g : Fin d → ℝ → ℂ := fun i t => if i ∈ S then Complex.exp (c * t) else 1
  let F : (Fin d → ℝ) → ℂ := fun x => ∏ i, g i (x i)
  have hFc : Continuous F := by
    refine continuous_finsetProd _ fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [g, hi, ite_true]; fun_prop
    · simp only [g, hi, ite_false]; fun_prop
  -- integral over a piece vanishes
  have hpiece : ∀ k, ∫ x in B.piece a pos σ k, F x = 0 := by
    intro k
    obtain ⟨i, hiS, r, hr⟩ := hS k
    unfold B.piece
    rw [show (Set.pi Set.univ fun i => Set.Icc (pos k i) (pos k i + (a (σ k i) : ℝ)))
      = Set.pi Set.univ fun i => Set.Icc (pos k i) (pos k i + (a (σ k i) : ℝ)) from rfl]
    simp only [F]
    rw [setIntegral_pi_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [g, hiS, ite_true]
    rw [integral_Icc_cexp c hc (by simp)]
    have : Complex.exp (c * ((pos k i + (a (σ k i) : ℝ) : ℝ) : ℂ)) = Complex.exp (c * (pos k i : ℂ)) := by
      have h1 : c * ((pos k i + (a (σ k i) : ℝ) : ℝ) : ℂ)
          = c * (pos k i : ℂ) + (r : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hcdef]; push_cast; rw [hr]; push_cast; field_simp
      rw [h1, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    rw [this]; simp
  -- integral over the box is nonzero
  have hbox : ∫ x in B.box A, F x ≠ 0 := by
    unfold B.box
    simp only [F]
    rw [setIntegral_pi_prod]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [g, hi, ite_true]
      rw [integral_Icc_cexp c hc (by simp)]
      refine div_ne_zero ?_ hc
      rw [sub_ne_zero]
      intro he
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at he
      obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 he
      apply hcon i hi
      have h2 : ((A i : ℤ) : ℂ) = ((m * z : ℤ) : ℂ) := by
        rw [hcdef] at hz
        push_cast at hz ⊢
        field_simp at hz
        exact_mod_cast hz
      have h3 : (A i : ℤ) = m * z := by exact_mod_cast h2
      exact Int.natCast_dvd_natCast.1 ⟨z, h3⟩
    · simp only [g, hi, ite_false]
      simp
      exact (hA i).ne'
  -- additivity
  have hint : IntegrableOn F (⋃ k, B.piece a pos σ k) volume := by
    rw [hU]
    refine ContinuousOn.integrableOn_compact ?_ hFc.continuousOn
    exact isCompact_univ_pi fun i => isCompact_Icc
  have hsum : ∫ x in ⋃ k, B.piece a pos σ k, F x = ∑' k, ∫ x in B.piece a pos σ k, F x := by
    refine integral_iUnion_ae (fun k => ?_) (fun k l hkl => piece_aedisjoint a ha pos σ hD hkl) hint
    refine MeasurableSet.nullMeasurableSet ?_
    exact MeasurableSet.univ_pi fun i => measurableSet_Icc
  rw [hU] at hsum
  apply hbox
  rw [hsum]
  simp [hpiece]


/-! ### Assembly -/

lemma bad_card {d n : ℕ} (a A : Fin d → ℕ) (ha : ∀ i, 0 < a i) (hA : ∀ i, 0 < A i)
    (hh : B.Harmonic a)
    (pos : Fin n → Fin d → ℝ) (σ : Fin n → Equiv.Perm (Fin d))
    (hU : (⋃ k, B.piece a pos σ k) = B.box A)
    (hD : ∀ k l, k ≠ l → Disjoint (B.openPiece a pos σ k) (B.openPiece a pos σ l))
    (i : Fin d) :
    (univ.filter (fun l => ¬ a i ∣ A l)).card ≤ (univ.filter (fun j => a j < a i)).card := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨l, hl, hdv⟩ := key a A ha hA pos σ hU hD (univ.filter (fun l => ¬ a i ∣ A l)) (a i)
    (ha i) (by
      intro k
      by_contra hno
      push Not at hno
      have hsub : (univ.filter (fun l => ¬ a i ∣ A l)).image (σ k) ⊆
          univ.filter (fun j => a j < a i) := by
        intro j hj
        simp only [mem_image, mem_filter, mem_univ, true_and] at hj
        obtain ⟨l, hl, rfl⟩ := hj
        have := hno l (by simpa using hl)
        simp only [mem_filter, mem_univ, true_and]
        by_contra hge
        exact this (hh i _ (not_lt.1 hge))
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (σ k).injective] at this
      omega)
  simp at hl
  exact hl hdv

theorem b_statement : B.Statement := by
  intro d a A ha hA hh n pos σ hU hD
  exact multiple_of_bad a A (bad_card a A ha hA hh pos σ hU hD)

/-- **de Bruijn's theorem (harmonic bricks).** -/
theorem main : A.Statement := equiv.2 b_statement

end TuriMath.DeBruijnBrick
