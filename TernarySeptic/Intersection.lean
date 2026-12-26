import TernarySeptic.Lines

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySeptic

open MvPolynomial Module

private theorem zero_of_dvd_smaller {f g : Polynomial} {a b : ℕ}
    (hf : f.IsHomogeneous a) (hg : g.IsHomogeneous b)
    (hf' : f ≠ 0) (h : b < a) (hd : f ∣ g) : g = 0 := by
  by_contra hn
  obtain ⟨v, hv⟩ := hd
  have hne : f * v ≠ 0 := hv ▸ hn
  have hv' := (mul_ne_zero_iff.mp hne).2
  have he := hg.totalDegree hn
  rw [hv, totalDegree_mul_of_isDomain hf' hv', hf.totalDegree hf'] at he
  omega

/-- The first relation between coprime forms has degree at least the sum
of their degrees, so there are no relations in degree seven here. -/
theorem pair_multiplication_injective {q r : Polynomial} {a b : ℕ}
    (ha : a ≤ 7) (hb : b ≤ 7) (hab : a + b = 8)
    (hq : q.IsHomogeneous a) (hr : r.IsHomogeneous b)
    (hqn : q ≠ 0) (hrn : r ≠ 0) (hcop : IsRelPrime q r) :
    Function.Injective ((toSeventhDegree ha hq).coprod (toSeventhDegree hb hr)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨A, B⟩ h
  have he : q * A.val + r * B.val = 0 := congrArg Subtype.val h
  have hd : q ∣ r * B.val := by
    refine ⟨-A.val, ?_⟩
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_right he
  have hB : B.val = 0 :=
    zero_of_dvd_smaller hq (show B.val.IsHomogeneous (7 - b) from B.property)
      hqn (by omega) (hcop.dvd_of_dvd_mul_left hd)
  have hd' : r ∣ q * A.val := by
    refine ⟨-B.val, ?_⟩
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left he
  have hA : A.val = 0 :=
    zero_of_dvd_smaller hr (show A.val.IsHomogeneous (7 - a) from A.property)
      hrn (by omega) (hcop.symm.dvd_of_dvd_mul_left hd')
  exact Prod.ext (Subtype.ext hA) (Subtype.ext hB)

private theorem complete_intersection_count {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a + b = 8) :
    36 ≤ (7 - a + 2).choose 2 + (7 - b + 2).choose 2 + a * b := by
  have h : a ≤ 7 := by omega
  have hb' : b = 8 - a := by omega
  subst b
  interval_cases a <;> decide

/-- A reduced complete intersection of apolar plane curves of complementary
degrees supports a decomposition of length at most the product of the degrees. -/
theorem rankLE_of_radical_pair {F q r : Polynomial} {a b : ℕ} (hF : Septic F)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = 8)
    (hq : q.IsHomogeneous a) (hr : r.IsHomogeneous b)
    (hqn : q ≠ 0) (hrn : r ≠ 0)
    (hcop : IsRelPrime q r) (hrad : (Ideal.span {q, r}).IsRadical)
    (hapq : ∀ D : Polynomial, D.IsHomogeneous (7 - a) → pairing F (q * D) = 0)
    (hapr : ∀ D : Polynomial, D.IsHomogeneous (7 - b) → pairing F (r * D) = 0) :
    RankLE F (a * b) := by
  have ha' : a ≤ 7 := by omega
  have hb' : b ≤ 7 := by omega
  let M := (toSeventhDegree ha' hq).coprod (toSeventhDegree hb' hr)
  have hinj : Function.Injective M := pair_multiplication_injective ha' hb' hab hq hr hqn hrn hcop
  apply rankLE_of_test_space hF (LinearMap.range M)
  · rintro D ⟨⟨A, B⟩, rfl⟩
    change pairing F (q * A.val + r * B.val) = 0
    rw [map_add, hapq _ A.property, hapr _ B.property, add_zero]
  · intro D hD
    have hv : D.val ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {q, r})) := by
      intro p hp
      have hpq : eval p q = 0 := hp q (Ideal.subset_span (by simp))
      have hpr : eval p r = 0 := hp r (Ideal.subset_span (by simp))
      apply hD p
      rintro E ⟨⟨A, B⟩, rfl⟩
      change eval p (q * A.val + r * B.val) = 0
      rw [map_add, map_mul, map_mul, hpq, hpr, zero_mul, zero_mul, add_zero]
    rw [vanishingIdeal_zeroLocus_eq_radical] at hv
    obtain ⟨A, B, h⟩ := Ideal.mem_span_pair.mp (hrad hv)
    rw [mul_comm A, mul_comm B] at h
    refine ⟨(⟨homogeneousComponent (7 - a) A, homogeneousComponent_mem _ _⟩,
      ⟨homogeneousComponent (7 - b) B, homogeneousComponent_mem _ _⟩), ?_⟩
    apply Subtype.ext
    change q * homogeneousComponent (7 - a) A + r * homogeneousComponent (7 - b) B = D.val
    rw [← homogeneousComponent_mul_left ha' hq, ← homogeneousComponent_mul_left hb' hr,
      ← map_add, h, homogeneousComponent_of_mem D.property, if_pos rfl]
  · rw [LinearMap.finrank_range_of_inj hinj, finrank_prod, finrank_forms, finrank_forms]
    exact complete_intersection_count ha hb hab

end TernarySeptic

end
