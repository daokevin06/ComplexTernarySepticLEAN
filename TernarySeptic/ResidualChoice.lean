import TernarySeptic.SimpleBase

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

noncomputable section
namespace TernarySeptic.Residual

open MvPolynomial SimpleQuarticBase UniqueFactorizationMonoid

private abbrev Pt := Fin 3 → ℂ

private theorem no_base {F P L : Polynomial}
    (hb : ∀ x : Pt, x ≠ 0 → IsBasePoint (pairing F) 3 4 x → eval x P = 0 ∧ eval x L = 0)
    (x : Pt) (hx : x ≠ 0) (ht : eval x P ≠ 0 ∨ eval x L ≠ 0) :
    ∃ A, Apolar F 4 A ∧ eval x A ≠ 0 := by
  have hn : ¬IsBasePoint (pairing F) 3 4 x :=
    fun h => ht.elim (fun e => e (hb x hx h).1) (fun e => e (hb x hx h).2)
  unfold IsBasePoint at hn
  push_neg at hn
  obtain ⟨A, ha, he, hne⟩ := hn
  refine ⟨A, ⟨ha, ?_⟩, hne⟩
  intro D hd
  rw [mul_comm]
  exact he D hd

private theorem zero_apolar (F : Polynomial) : Apolar F 4 0 := by
  refine ⟨isHomogeneous_zero _ _ _, ?_⟩
  intro D _
  rw [zero_mul, map_zero]

private theorem initial {F P L q : Polynomial} (R : Polynomial)
    (hL : L.IsHomogeneous 1) (hn : q ≠ 0) (hc : IsRelPrime q L)
    (hb : ∀ x : Pt, x ≠ 0 → IsBasePoint (pairing F) 3 4 x → eval x P = 0 ∧ eval x L = 0) :
    ∃ A, Apolar F 4 A ∧ IsRelPrime q (R + L * A) := by
  let U : Set Polynomial := {r | ∃ A, Apolar F 4 A ∧ r = R + L * A}
  have hu : U.Nonempty := ⟨_, 0, zero_apolar F, rfl⟩
  have hs : AffineFamily U := by
    rintro _ ⟨A, ha, rfl⟩ _ ⟨B, hB, rfl⟩ c
    refine ⟨_, ha.pencil (R := B - A) ⟨hB.1.sub ha.1, ?_⟩ c, ?_⟩
    · intro D hd
      rw [sub_mul, map_sub, hB.2 D hd, ha.2 D hd, sub_self]
    ring
  have ht : ∀ g : Polynomial, Prime g → g ∣ q →
      ∃ x : Pt, eval x g = 0 ∧ ∃ r ∈ U, eval x r ≠ 0 := by
    intro g hg hd
    have hx : ∃ x : Pt, eval x g = 0 ∧ eval x L ≠ 0 := by
      by_contra! h
      exact hg.not_unit (hc hd (dvd_of_vanishes_on_reduced hg.squarefree h))
    obtain ⟨x, hz, hxl⟩ := hx
    have hxn : x ≠ 0 := by
      intro h
      have he : x = (0 : ℂ) • x := by rw [zero_smul, h]
      apply hxl
      rw [he, eval_smul_of_homogeneous hL, pow_one, zero_mul]
    refine ⟨x, hz, ?_⟩
    by_cases he : eval x R = 0
    · obtain ⟨A, ha, hxa⟩ := no_base hb x hxn (Or.inr hxl)
      refine ⟨_, ⟨A, ha, rfl⟩, ?_⟩
      rw [map_add, he, zero_add, map_mul]
      exact mul_ne_zero hxl hxa
    exact ⟨R, ⟨0, zero_apolar F, by rw [mul_zero, add_zero]⟩, he⟩
  obtain ⟨r, ⟨A, ha, rfl⟩, hcop⟩ := coprime_from_samples hn hs hu ht
  exact ⟨A, ha, hcop⟩

private theorem coprime {L q R : Polynomial}
    (hL : L.IsHomogeneous 1) (hn : q ≠ 0) (hc : IsRelPrime q L)
    (ht : ∀ x : Pt, x ≠ 0 → eval x q = 0 → eval x R = 0 → eval x L ≠ 0 →
      ∃ i j, eval x (pderiv i q * pderiv j R - pderiv j q * pderiv i R) ≠ 0) :
    IsRelPrime q R := by
  apply (isRelPrime_iff_no_prime_factors hn).mpr
  intro g hd hD hg
  have hx : ∃ x : Pt, eval x g = 0 ∧ eval x L ≠ 0 := by
    by_contra! h
    exact hg.not_unit (hc hd (dvd_of_vanishes_on_reduced hg.squarefree h))
  obtain ⟨x, hz, hxl⟩ := hx
  have hxn : x ≠ 0 := by
    intro h
    have he : x = (0 : ℂ) • x := by rw [zero_smul, h]
    apply hxl
    rw [he, eval_smul_of_homogeneous hL, pow_one, zero_mul]
  obtain ⟨U, rfl⟩ := hd
  obtain ⟨V, rfl⟩ := hD
  obtain ⟨i, j, hij⟩ := ht x hxn (by rw [map_mul, hz, zero_mul]) (by rw [map_mul, hz, zero_mul]) hxl
  apply hij
  simp only [pderiv_mul, map_sub, map_add, map_mul, hz, zero_mul, add_zero]
  ring

private theorem scalar_exceptions (A M D : Polynomial) (u : Finset Pt)
    (hM : ∀ x ∈ u, eval x M ≠ 0) (hD : ∀ x ∈ u, eval x D ≠ 0) :
    ∃ bad : Finset ℂ, ∀ t ∉ bad, ∀ x ∈ u, eval x (A + C t * (M * D)) ≠ 0 := by
  have h (x : u) : eval x.val A ≠ 0 ∨ eval x.val (M * D) ≠ 0 := by
    right
    rw [map_mul]
    exact mul_ne_zero (hM _ x.property) (hD _ x.property)
  obtain ⟨bad, hbad⟩ := exceptions (fun x : u => (aeval (R := ℂ) x.val).toLinearMap)
    A (M * D) h
  exact ⟨bad, fun t ht x hx => hbad t ht ⟨x, hx⟩⟩

private theorem off_line {L q R : Polynomial}
    (hL : L.IsHomogeneous 1) (hq : q.IsHomogeneous 4) (hsq : Squarefree q)
    (hR : R.IsHomogeneous 5) (hc : IsRelPrime q R) :
    ∃ u : Finset Pt, (∀ x ∈ u, x ≠ 0 ∧ eval x L ≠ 0) ∧
      ∀ r : Polynomial, r.IsHomogeneous 5 → (∀ x ∈ u, eval x r ≠ 0) →
      ∀ x : Pt, x ≠ 0 → eval x q = 0 → eval x r = 0 → eval x L ≠ 0 →
      (∃ i, eval x (pderiv i q) ≠ 0) ∧ eval x R ≠ 0 := by
  classical
  have hrn : R ≠ 0 := by
    intro hz
    have hu := hc (dvd_refl q) (show q ∣ R by simp [hz])
    have he := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [hq.totalDegree hsq.ne_zero] at he
    exact (by decide : (4 : ℕ) ≠ 0) he
  obtain ⟨v, hv, hs⟩ := finite_projective_singular (by decide : 1 ≤ 4) hq hsq
  obtain ⟨w, hw, hi⟩ := finite_projective_intersection hq hR hsq.ne_zero hrn hc
  let u := (v ∪ w).filter (fun x => eval x L ≠ 0)
  refine ⟨u, ?_, ?_⟩
  · intro x hx
    obtain ⟨hy, hz⟩ := Finset.mem_filter.mp hx
    refine ⟨?_, hz⟩
    rcases Finset.mem_union.mp hy with h | h
    · exact hv x h
    · exact (hw x h).1
  intro r hr hn x hx hq' hr' hL'
  have he (y : Pt) (hy : y ∈ v ∪ w) (c : ℂ) (hc' : c ≠ 0) (e : x = c • y) : False := by
    have hyl : eval y L ≠ 0 := by
      intro hz
      exact hL' (by rw [e, eval_smul_of_homogeneous hL, hz, mul_zero])
    rw [e, eval_smul_of_homogeneous hr] at hr'
    exact mul_ne_zero (pow_ne_zero _ hc') (hn y (Finset.mem_filter.mpr ⟨hy, hyl⟩)) hr'
  constructor
  · by_contra! hz
    obtain ⟨y, hy, c, hcy, e⟩ := hs x hx hq' hz
    exact he y (Finset.mem_union_left _ hy) c hcy e
  intro hz
  obtain ⟨y, hy, c, hcy, e⟩ := hi x hx hq' hz
  exact he y (Finset.mem_union_right _ hy) c hcy e

private theorem on_line {P L q : Polynomial}
    (hP : P.IsHomogeneous 1) (hL : L.IsHomogeneous 1) (hLn : L ≠ 0)
    (hq : q.IsHomogeneous 4) (hsq : Squarefree q) (hc : IsRelPrime q L) :
    ∃ v : Finset Pt, (∀ x ∈ v, x ≠ 0 ∧ eval x P ≠ 0) ∧
      ∀ s : Polynomial, s.IsHomogeneous 5 → (∀ x ∈ v, eval x s ≠ 0) →
      ∀ x : Pt, x ≠ 0 → eval x q = 0 → eval x L = 0 → eval x P ≠ 0 →
      eval x s ≠ 0 := by
  classical
  obtain ⟨w, hw, he⟩ := finite_projective_intersection hq hL hsq.ne_zero hLn hc
  let v := w.filter (fun x => eval x P ≠ 0)
  refine ⟨v, ?_, ?_⟩
  · intro x hx
    obtain ⟨hy, hz⟩ := Finset.mem_filter.mp hx
    exact ⟨(hw x hy).1, hz⟩
  intro s hs hn x hx hxq hxl hxp
  obtain ⟨y, hy, c, hcy, rfl⟩ := he x hx hxq hxl
  have hyp : eval y P ≠ 0 := by
    intro hz
    exact hxp (by rw [eval_smul_of_homogeneous hP, hz, mul_zero])
  rw [eval_smul_of_homogeneous hs]
  exact mul_ne_zero (pow_ne_zero _ hcy) (hn y (Finset.mem_filter.mpr ⟨hy, hyp⟩))

/-- Perturbing a related pair of quintics by the same apolar quartic
preserves their relation. The first section is transverse away from the
line, and the second is nonzero at every common point on the line. -/
theorem choose {F P L q R S : Polynomial}
    (hP : P.IsHomogeneous 1) (hL : L.IsHomogeneous 1) (hLn : L ≠ 0)
    (hq : q.IsHomogeneous 4) (hsq : Squarefree q)
    (hR : R.IsHomogeneous 5) (hS : S.IsHomogeneous 5)
    (hc : IsRelPrime q L)
    (hb : ∀ x : Pt, x ≠ 0 → IsBasePoint (pairing F) 3 4 x → eval x P = 0 ∧ eval x L = 0)
    (hr : ∀ x : Pt, x ≠ 0 → eval x P = 0 → eval x L = 0 → eval x R ≠ 0) :
    ∃ B, Apolar F 4 B ∧ IsRelPrime q (R + L * B) ∧
      (∀ x : Pt, x ≠ 0 → eval x q = 0 → eval x (R + L * B) = 0 → eval x L ≠ 0 →
        ∃ i j, eval x (pderiv i q * pderiv j (R + L * B) - pderiv j q * pderiv i (R + L * B)) ≠ 0) ∧
      ∀ x : Pt, x ≠ 0 → eval x q = 0 → eval x (R + L * B) = 0 → eval x L = 0 →
        eval x (S + P * B) ≠ 0 := by
  classical
  obtain ⟨A, ha, hcop⟩ := initial R hL hsq.ne_zero hc hb
  obtain ⟨u, hu, hu'⟩ := off_line hL hq hsq (hR.add (hL.mul ha.1)) hcop
  obtain ⟨v, hv, hv'⟩ := on_line hP hL hLn hq hsq hc
  let w := u ∪ v
  have hex (x : w) : ∃ D, Apolar F 4 D ∧ eval x.val D ≠ 0 := by
    rcases Finset.mem_union.mp x.property with hx | hx
    · exact no_base hb _ (hu _ hx).1 (Or.inr (hu _ hx).2)
    · exact no_base hb _ (hv _ hx).1 (Or.inl (hv _ hx).2)
  obtain ⟨D, hd, he⟩ := avoid_tests (fun x : w => (aeval (R := ℂ) x.val).toLinearMap) hex
  obtain ⟨a, hro⟩ := scalar_exceptions (R + L * A) L D u (fun x hx => (hu x hx).2)
    (fun x hx => he ⟨x, Finset.mem_union_left _ hx⟩)
  obtain ⟨b, hso⟩ := scalar_exceptions (S + P * A) P D v (fun x hx => (hv x hx).2)
    (fun x hx => he ⟨x, Finset.mem_union_right _ hx⟩)
  let r := R + L * A
  obtain ⟨t, ht, _, htr⟩ := choose_parameter_avoiding (a ∪ b) q r (r + L * D) ∅
    (fun x hx => (Finset.notMem_empty x hx).elim)
  have hta := hro t (fun h => ht (Finset.mem_union_left _ h))
  have htb := hso t (fun h => ht (Finset.mem_union_right _ h))
  let B := A + C t * D
  have hB : Apolar F 4 B := ha.pencil hd t
  have er : R + L * A + C t * (L * D) = R + L * B := by
    unfold B
    ring
  have es : S + P * A + C t * (P * D) = S + P * B := by
    unfold B
    ring
  rw [er] at hta
  rw [es] at htb
  rw [add_sub_cancel_left, show r + C t * (L * D) = R + L * B from er] at htr
  have htran : ∀ x : Pt, x ≠ 0 → eval x q = 0 → eval x (R + L * B) = 0 → eval x L ≠ 0 →
      ∃ i j, eval x (pderiv i q * pderiv j (R + L * B) - pderiv j q * pderiv i (R + L * B)) ≠ 0 := by
    intro x hx hxq hxr hxl
    obtain ⟨hi, hn⟩ := hu' _ (hR.add (hL.mul hB.1)) hta x hx hxq hxr hxl
    exact htr x hxq hxr hi (fun h => (hn h).elim)
  refine ⟨B, hB, coprime hL hsq.ne_zero hc htran, htran, ?_⟩
  intro x hx hxq hxr hxl
  apply hv' _ (hS.add (hP.mul hB.1)) htb x hx hxq hxl
  intro hxp
  rw [map_add, map_mul, hxl, zero_mul, add_zero] at hxr
  exact hr x hx hxp hxl hxr

end TernarySeptic.Residual
end
