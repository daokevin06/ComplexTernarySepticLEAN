import TernarySeptic.OnePower

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic
open MvPolynomial SimpleQuarticBase

namespace OnePower

/-- Every nonzero restriction to the component has an independent companion. -/
def Wide (F P : Polynomial) : Prop :=
  ∀ A, Apolar F 4 A → ¬ P ∣ A → ∃ B, Apolar F 4 B ∧ ∀ c : ℂ, ¬ P ∣ B + C c * A

theorem avoid_linear_test {F P A : Polynomial} (hp : Prime P)
    (hw : Wide F P) (L : Polynomial →ₗ[ℂ] ℂ) (ha : Apolar F 4 A) (hn : L A ≠ 0) :
    ∃ B, Apolar F 4 B ∧ L B = 0 ∧ ¬ P ∣ B := by
  have hex : ∃ B, Apolar F 4 B ∧ ∀ c : ℂ, ¬ P ∣ B + C c * A := by
    by_cases hd : P ∣ A
    · obtain ⟨B, hb, hc⟩ := exists_coprime_apolar F hp.ne_zero 4 (by decide)
      refine ⟨B, hb, ?_⟩
      intro c h
      exact hp.not_unit (hc (dvd_refl P) ((dvd_add_left (dvd_mul_of_dvd_right hd _)).mp h))
    exact hw A ha hd
  obtain ⟨B, hb, hB⟩ := hex
  refine ⟨_, hb.pencil ha (-L B / L A), ?_, hB _⟩
  rw [map_add, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
    div_mul_cancel₀ _ hn, add_neg_cancel]

private theorem choose_coprime {F Q : Polynomial} {ξ : Point}
    (hq : Q ≠ 0) (hw : ∀ P, Prime P → P ∣ Q → Wide F P)
    (hne : ¬ IsBasePoint (pairing F) 3 4 ξ) :
    ∃ R, Apolar F 4 R ∧ eval ξ R = 0 ∧ IsRelPrime Q R := by
  let S : Set Polynomial := {R | Apolar F 4 R ∧ eval ξ R = 0}
  have hs : AffineFamily S := by
    intro A ha B hb c
    refine ⟨ha.1.pencil ⟨hb.1.1.sub ha.1.1, ?_⟩ c, ?_⟩
    · intro D hd
      rw [sub_mul, map_sub, hb.1.2 D hd, ha.1.2 D hd, sub_self]
    · rw [map_add, map_mul, map_sub, ha.2, hb.2, sub_self, mul_zero, add_zero]
  have he : S.Nonempty := by
    exact ⟨0, ⟨isHomogeneous_zero _ _ _, fun D _ => by rw [zero_mul, map_zero]⟩, map_zero _⟩
  have ht (P : Polynomial) (hp : Prime P) (hd : P ∣ Q) :
      ∃ p : Point, eval p P = 0 ∧ ∃ B ∈ S, eval p B ≠ 0 := by
    unfold IsBasePoint at hne
    push_neg at hne
    obtain ⟨A, ha, hap, hn⟩ := hne
    have ha' : Apolar F 4 A := by
      refine ⟨ha, ?_⟩
      intro D hD
      rw [mul_comm]
      exact hap D hD
    obtain ⟨B, hb, hz, hnd⟩ :=
      avoid_linear_test hp (hw P hp hd) (aeval (R := ℂ) ξ).toLinearMap ha' hn
    by_contra h
    apply hnd
    apply dvd_of_vanishes_on_reduced hp.squarefree
    intro p hP
    by_contra hn'
    exact h ⟨p, hP, B, ⟨hb, hz⟩, hn'⟩
  obtain ⟨R, hr, hc⟩ := coprime_from_samples hq hs he ht
  exact ⟨R, hr.1, hr.2, hc⟩


def Repairable (F P : Polynomial) (p : Point) : Prop :=
  (∃ E, Lifts F 3 E p ∧ ¬P ∣ E) ∨
  (∃ A B, Apolar F 4 A ∧ Apolar F 4 B ∧ ∃ i j, minor p i j B A ≠ 0) ∨
  (∃ B, Apolar F 4 B ∧ (∃ i, eval p (pderiv i B) ≠ 0) ∧
    ∃ E : Polynomial, E.IsHomogeneous 3 ∧ (¬P ∣ E) ∧
      ∃ v, ∀ A : Polynomial, A.IsHomogeneous 4 → pairing F (E * A) = tangentEval p v A)

private def gradient (p : Point) (i : Fin 3) : Polynomial →ₗ[ℂ] ℂ where
  toFun A := eval p (pderiv i A)
  map_add' A B := by rw [map_add, map_add]
  map_smul' c A := by
    change eval p (pderiv i (c • A)) = c * eval p (pderiv i A)
    rw [MvPolynomial.smul_eq_C_mul, pderiv_C_mul, map_mul, eval_C]

private theorem repair_test {F P : Polynomial} {p : Point}
    (hp : Prime P) (hw : Wide F P) (hr : Repairable F P p) :
    ∃ H : Polynomial, (¬ P ∣ H) ∧ ∀ ξ : Point, (∃ A, Lifts F 4 A ξ) → eval ξ H ≠ 0 →
      ∃ A, Lifts F 4 A ξ ∧ Repairs F ξ p A := by
  rcases hr with ⟨E, he, hn⟩ | ⟨A, B, ha, hb, i, j, ht⟩ | ⟨B, hb, ⟨i, hi⟩, E, he, hn, v, ht⟩
  · exact ⟨E, hn, fun _ ha hx => repair_by_value ha he hx⟩
  · exact ⟨1, hp.not_dvd_one, fun _ hA _ => repair_simple hA ha hb ht⟩
  obtain ⟨D, hd, hz, hnd⟩ := avoid_linear_test hp hw (gradient p i) hb hi
  refine ⟨E * D, fun h => (hp.dvd_or_dvd h).elim hn hnd, ?_⟩
  intro ξ hA hξ
  rw [map_mul] at hξ
  obtain ⟨hE, hD⟩ := mul_ne_zero_iff.mp hξ
  let c := -eval ξ B / eval ξ D
  have hzc : eval ξ (B + C c * D) = 0 := by
    rw [map_add, map_mul, eval_C, show c = -eval ξ B / eval ξ D from rfl,
      div_mul_cancel₀ _ hD, add_neg_cancel]
  have hi' : eval p (pderiv i (B + C c * D)) ≠ 0 := by
    change eval p (pderiv i D) = 0 at hz
    rw [map_add, pderiv_C_mul, map_add, map_mul, hz, mul_zero, add_zero]
    exact hi
  exact repair_by_tangent hA (hb.pencil hd c) hzc hi' he hE ht

private theorem test_point {P A : Polynomial} (hp : Prime P) (ha : ¬P ∣ A)
    (u : Finset Point) (H : Point → Polynomial) (hh : ∀ x ∈ u, ¬P ∣ H x) :
    ∃ ξ : Point, eval ξ P = 0 ∧ eval ξ A ≠ 0 ∧ ∀ x ∈ u, eval ξ (H x) ≠ 0 := by
  classical
  have hx : ∃ V : Polynomial, (¬P ∣ V) ∧ ∀ ξ : Point, eval ξ V ≠ 0 →
      eval ξ A ≠ 0 ∧ ∀ x ∈ u, eval ξ (H x) ≠ 0 := by
    induction u using Finset.induction_on with
    | empty => exact ⟨A, ha, fun _ h => ⟨h, fun _ hx => (Finset.notMem_empty _ hx).elim⟩⟩
    | insert x u _ ih =>
      obtain ⟨V, hv, ht⟩ := ih (fun y hy => hh y (Finset.mem_insert_of_mem hy))
      refine ⟨H x * V, fun hd => (hp.dvd_or_dvd hd).elim (hh x (Finset.mem_insert_self _ _)) hv, ?_⟩
      intro ξ hξ
      rw [map_mul] at hξ
      obtain ⟨hH, hV⟩ := mul_ne_zero_iff.mp hξ
      refine ⟨(ht ξ hV).1, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hH
      · exact (ht ξ hV).2 y hy'
  obtain ⟨V, hv, ht⟩ := hx
  by_contra h
  apply hv
  apply dvd_of_vanishes_on_reduced hp.squarefree
  intro ξ hξ
  by_contra hne
  exact h ⟨ξ, hξ, ht ξ hne⟩

private theorem repairs_scale {A F : Polynomial} {ξ p : Point}
    (ha : A.IsHomogeneous 4) (h : Repairs F ξ p A) {c : ℂ} (hc : c ≠ 0) :
    Repairs F ξ (c • p) A := by
  rcases h with h | ⟨B, hb, hz, i, j, ht⟩
  · left
    rw [eval_smul_of_homogeneous ha]
    exact mul_ne_zero (pow_ne_zero _ hc) h
  refine Or.inr ⟨B, hb, hz, i, j, ?_⟩
  have hd := ((homogeneous_pderiv (by decide : 1 ≤ 4) hb.1 i).mul
    (homogeneous_pderiv (by decide : 1 ≤ 4) ha j)).sub
      ((homogeneous_pderiv (by decide : 1 ≤ 4) hb.1 j).mul
        (homogeneous_pderiv (by decide : 1 ≤ 4) ha i))
  change eval (c • p) (pderiv i B * pderiv j A - pderiv j B * pderiv i A) ≠ 0
  rw [eval_smul_of_homogeneous hd]
  exact mul_ne_zero (pow_ne_zero _ hc) ht

/-- A general point on a cubic component can be chosen so the same
single power repairs every old quartic base point simultaneously. -/
theorem component_bound {F Q P : Polynomial} (hF : Septic F) (hQ : Apolar F 3 Q)
    (hq : Q ≠ 0) (hp : Prime P) (hk : ∀ D, Apolar F 3 D → P ∣ D)
    (hw : ∀ d, Prime d → d ∣ Q → Wide F d)
    (hr : ∀ p : Point, p ≠ 0 → IsBasePoint (pairing F) 3 4 p → Repairable F P p) :
    RankLE F 17 := by
  classical
  obtain ⟨u, hu, hcover⟩ := finite_projective_base (pairing F) 3 4 (by decide) (by decide)
  choose H hnd htest using fun x : u =>
    repair_test hp (hw P hp (hk Q hQ)) (hr x.val (hu _ x.property).1 (hu _ x.property).2)
  let K (x : Point) := if h : x ∈ u then H ⟨x, h⟩ else 1
  have hK : ∀ x ∈ u, ¬ P ∣ K x := by
    intro x hx
    simpa only [K, dif_pos hx] using hnd ⟨x, hx⟩
  obtain ⟨A, ha, hac⟩ := exists_coprime_apolar F hp.ne_zero 4 (by decide)
  have had : ¬P ∣ A := fun h => hp.not_unit (hac (dvd_refl P) h)
  obtain ⟨ξ, hz, hn, hg⟩ := test_point hp had u K hK
  have he (D : Polynomial) (hd : Apolar F 3 D) : eval ξ D = 0 := by
    obtain ⟨R, rfl⟩ := hk D hd
    rw [map_mul, hz, zero_mul]
  have hne : ¬ IsBasePoint (pairing F) 3 4 ξ := by
    intro hb
    apply hn
    apply hb _ ha.1
    intro D hd
    rw [mul_comm]
    exact ha.2 D hd
  obtain ⟨R, hR, hzr, hc⟩ := choose_coprime hq hw hne
  have hrn : R ≠ 0 := by
    intro h
    exact hp.not_unit (hc (hk Q hQ) (by simp [h]))
  apply rankLE_of_quartic_shift hF he hne hQ hq hR hrn hzr hc
  intro p hpn hb
  obtain ⟨x, hx, c, hcn, rfl⟩ := hcover p hpn hb
  have hl := lift_of_vanishing (F := F) (b := 4) (by decide) ξ he
  have htx := hg x hx
  rw [show K x = H ⟨x, hx⟩ by simp only [K, dif_pos hx]] at htx
  obtain ⟨B, hB, hgood⟩ := htest ⟨x, hx⟩ ξ hl htx
  exact ⟨B, hB, repairs_scale hB.1 hgood hcn⟩

end OnePower
end TernarySeptic
end
