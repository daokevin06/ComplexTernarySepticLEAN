import TernarySeptic.Component
import TernarySeptic.MiddleRank
import TernarySeptic.DoubleSystem

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 150000

noncomputable section
namespace TernarySeptic.Triple
open MvPolynomial Module Double OnePower

def W (F : Polynomial) := LinearMap.ker (contraction (pairing F) 4 3)

theorem apolar_mem {F A : Polynomial} (ha : Apolar F 4 A) :
    (⟨A, ha.1⟩ : Forms 4) ∈ W F := by
  apply LinearMap.mem_ker.mpr
  exact LinearMap.ext (fun D => ha.2 D.val D.property)

theorem strict_dim {U V : Submodule ℂ (Forms 4)}
    (hs : U ≤ V) {A : Forms 4} (ha : A ∈ V) (hn : A ∉ U) :
    finrank ℂ U < finrank ℂ V := by
  by_contra! h
  exact hn ((Submodule.eq_of_le_of_finrank_le hs h).symm ▸ ha)

theorem wide_dim {F P : Polynomial} (hr : middleRank F = 9)
    (hp : Prime P) (hw : Wide F P) :
    finrank ℂ (W F ⊓ multiples P 4 : Submodule ℂ (Forms 4)) ≤ 4 := by
  have hw6 : finrank ℂ (W F) = 6 := by
    have h := (contraction (pairing F) 4 3).finrank_range_add_finrank_ker
    rw [contraction_rank_symm, finrank_forms] at h
    change middleRank F + finrank ℂ (W F) = 15 at h
    omega
  obtain ⟨A, ha, hc⟩ := exists_coprime_apolar F hp.ne_zero 4 (by decide)
  have ht : ∃ ξ : Point, eval ξ P = 0 ∧ eval ξ A ≠ 0 := by
    by_contra! h
    exact hp.not_unit (hc (dvd_refl P) (dvd_of_vanishes_on_reduced hp.squarefree h))
  obtain ⟨ξ, hz, hn⟩ := ht
  obtain ⟨B, hb, he, hnd⟩ := avoid_linear_test hp hw (aeval (R := ℂ) ξ).toLinearMap ha hn
  let K := W F ⊓ LinearMap.ker (pointEval 4 ξ)
  let Z := W F ⊓ multiples P 4
  have hs : Z ≤ K := by
    intro R hR
    refine ⟨hR.1, ?_⟩
    obtain ⟨T, ht⟩ : P ∣ R.val := hR.2
    change eval ξ R.val = 0
    rw [ht, map_mul, hz, zero_mul]
  have hk : finrank ℂ K < finrank ℂ (W F) :=
    strict_dim inf_le_left (apolar_mem ha) (fun h => hn h.2)
  have hu : finrank ℂ Z < finrank ℂ K :=
    strict_dim hs (A := ⟨B, hb.1⟩) ⟨apolar_mem hb, he⟩ (fun h => hnd h.2)
  change finrank ℂ Z ≤ 4
  omega

def times (Q : Polynomial) (hQ : Q.IsHomogeneous 3) :
    Forms 1 →ₗ[ℂ] Forms 4 where
  toFun D := ⟨Q * D.val, hQ.mul (show D.val.IsHomogeneous 1 from D.property)⟩
  map_add' D E := Subtype.ext (mul_add _ _ _)
  map_smul' c D := Subtype.ext (show Q * (c • D.val) = c • (Q * D.val) by rw [mul_smul_comm])

/-- A quartic divisible by the double line but not the triple line fills
the unique extra direction allowed by width at least two. -/
theorem double_factor {F P U : Polynomial} (hr : middleRank F = 9)
    (hp : Prime P) (hq : Apolar F 3 (P * P * P)) (hw : Wide F P)
    (hu : Apolar F 4 (P * P * U)) (hn : ¬ P ∣ U) :
    ∀ B, Apolar F 4 B → P ∣ B → P * P ∣ B := by
  let T := times _ hq.1
  let V := W F ⊓ multiples (P * P) 4
  let Z := W F ⊓ multiples P 4
  have hi : Function.Injective T := by
    intro D E he
    exact Subtype.ext (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hp.ne_zero hp.ne_zero)
      hp.ne_zero) (congrArg Subtype.val he))
  have ht : LinearMap.range T ≤ V := by
    rintro _ ⟨D, rfl⟩
    have hd : Apolar F 4 (P * P * P * D.val) := by
      refine ⟨hq.1.mul (show D.val.IsHomogeneous 1 from D.property), ?_⟩
      intro E he
      rw [mul_assoc]
      exact hq.2 _ ((show D.val.IsHomogeneous 1 from D.property).mul he)
    exact ⟨apolar_mem hd, dvd_mul_of_dvd_left (dvd_mul_right _ _) _⟩
  have hx : (⟨P * P * U, hu.1⟩ : Forms 4) ∉ LinearMap.range T := by
    rintro ⟨D, he⟩
    have e : P * P * P * D.val = P * P * U := congrArg Subtype.val he
    rw [mul_assoc] at e
    exact hn ⟨D.val, (mul_left_cancel₀ (mul_ne_zero hp.ne_zero hp.ne_zero) e).symm⟩
  have hd := strict_dim ht ⟨apolar_mem hu, dvd_mul_right _ _⟩ hx
  rw [LinearMap.finrank_range_of_inj hi, finrank_forms] at hd
  have hv : V ≤ Z := fun _ h => ⟨h.1, (dvd_mul_right P P).trans h.2⟩
  have he : V = Z := by
    apply Submodule.eq_of_le_of_finrank_le hv
    have hz : finrank ℂ Z ≤ 4 := wide_dim hr hp hw
    change 3 < finrank ℂ V at hd
    omega
  intro B hb hdiv
  have hm : (⟨B, hb.1⟩ : Forms 4) ∈ Z := ⟨apolar_mem hb, hdiv⟩
  rw [← he] at hm
  exact hm.2

theorem cancel {P U : Polynomial} (hp : Prime P)
    (h : P * P ∣ P * U) : P ∣ U := by
  obtain ⟨V, hv⟩ := h
  rw [mul_assoc] at hv
  exact ⟨V, mul_left_cancel₀ hp.ne_zero hv⟩

theorem lift_kills {F E M : Polynomial} {p : Point} (he : Lifts F 3 E p)
    (hm : M.IsHomogeneous 1) (hz : eval p M = 0) : Apolar F 4 (E * M) := by
  refine ⟨he.1.mul hm, ?_⟩
  intro D hd
  rw [mul_assoc, he.2 _ (hm.mul hd), map_mul, hz, zero_mul]

theorem pure_lift {F P E : Polynomial} {p : Point}
    (hr : middleRank F = 9) (hP : P.IsHomogeneous 1) (hp : Prime P)
    (hq : Apolar F 3 (P * P * P)) (hw : Wide F P) (hz : eval p P = 0)
    (he : Lifts F 3 E p) (hd : P ∣ E) :
    ∃ S : Polynomial, S.IsHomogeneous 1 ∧ E = P * P * S := by
  obtain ⟨U, hu, rfl⟩ := divide_line hP (by decide) he.1 hd
  have hd' : P ∣ U := by
    by_contra hn
    have hh : Apolar F 4 (P * P * U) := by
      rw [show P * P * U = P * U * P by ring]
      exact lift_kills he hP hz
    obtain ⟨M, hm, hmz, hnm⟩ := exists_line_not_dvd hp p
    have hh' := double_factor hr hp hq hw hh hn _ (lift_kills he hm hmz)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    rw [mul_assoc] at hh'
    exact (hp.dvd_or_dvd (cancel hp hh')).elim hn hnm
  obtain ⟨S, hs, rfl⟩ := divide_line hP (by decide) hu hd'
  exact ⟨S, hs, (mul_assoc _ _ _).symm⟩

theorem lift_not_triple {F P S : Polynomial} {p : Point}
    (hP : P.IsHomogeneous 1) (hq : Apolar F 3 (P * P * P))
    (hn : p ≠ 0) (hs : S.IsHomogeneous 1) (he : Lifts F 3 (P * P * S) p) :
    ¬ P ∣ S := by
  intro hd
  obtain ⟨T, ht, rfl⟩ := divide_line hP (by decide) hs hd
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hn
  change p k ≠ 0 at hk
  have h := he.2 _ (isHomogeneous_X_pow k 4)
  rw [← mul_assoc (P * P) P T, mul_assoc (P * P * P), hq.2 _ (ht.mul (isHomogeneous_X_pow k 4)),
    map_pow, eval_X] at h
  exact pow_ne_zero _ hk h.symm

theorem tangential_relation {F P E D L : Polynomial} {p v : Point}
    (he : Lifts F 3 E p) (hd : D.IsHomogeneous 3)
    (ht : ∀ R : Polynomial, R.IsHomogeneous 4 → pairing F (D * R) = tangentEval p v R)
    (hP : P.IsHomogeneous 1) (hz : eval p P = 0)
    (hl : L.IsHomogeneous 1) (hn : eval p L ≠ 0) :
    Apolar F 4 (D * P - C (tangentEval p v P / eval p L) * (E * L)) := by
  refine ⟨(hd.mul hP).sub ((he.1.mul hl).C_mul _), ?_⟩
  intro R hr
  have htr : tangentEval p v (P * R) = tangentEval p v P * eval p R := by
    change (∑ i, v i * eval p (pderiv i (P * R))) =
      (∑ i, v i * eval p (pderiv i P)) * eval p R
    simp only [pderiv_mul, map_add, map_mul, hz, zero_mul, add_zero, Finset.sum_mul, mul_assoc]
  rw [sub_mul, mul_assoc D, mul_assoc (C _), mul_assoc E, ← MvPolynomial.smul_eq_C_mul,
    map_sub, map_smul, ht _ (hP.mul hr), he.2 _ (hl.mul hr), htr,
    smul_eq_mul, map_mul, ← mul_assoc, div_mul_cancel₀ _ hn, sub_self]

theorem tangent_lift {F P S D : Polynomial} {p v : Point}
    (hr : middleRank F = 9) (hP : P.IsHomogeneous 1) (hp : Prime P)
    (hq : Apolar F 3 (P * P * P)) (hw : Wide F P) (hz : eval p P = 0)
    (hn : p ≠ 0) (hs : S.IsHomogeneous 1) (he : Lifts F 3 (P * P * S) p)
    (hd : D.IsHomogeneous 3)
    (ht : ∀ R : Polynomial, R.IsHomogeneous 4 → pairing F (D * R) = tangentEval p v R) :
    ∃ T : Polynomial, T.IsHomogeneous 1 ∧ D = P * P * T := by
  obtain ⟨M, hm, hmz, hnm⟩ := exists_line_not_dvd hp p
  have hu : Apolar F 4 (P * P * (S * M)) := by
    rw [← mul_assoc]
    exact lift_kills he hm hmz
  have hnd : ¬ P ∣ S * M :=
    fun h => (hp.dvd_or_dvd h).elim (lift_not_triple hP hq hn hs he) hnm
  have hall := double_factor hr hp hq hw hu hnd
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hn
  have hx : eval p (X k) ≠ 0 := by
    rw [eval_X]
    exact hk
  have haux (N : Polynomial) (hN : N.IsHomogeneous 1) (hnz : eval p N = 0)
      (hdiv : P ∣ D * N) : P * P ∣ D * N := by
    have hq' := tangential_relation he hd ht hN hnz (isHomogeneous_X ℂ k) hx
    have hd' : P * P ∣ C (tangentEval p v N / eval p (X k)) * (P * P * S * X k) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    exact (dvd_sub_left hd').mp
      (hall _ hq' (dvd_sub hdiv ((dvd_mul_right P P).trans hd')))
  have hdv := haux P hP hz (dvd_mul_left _ _)
  rw [mul_comm D] at hdv
  obtain ⟨U, hU, rfl⟩ := divide_line hP (by decide) hd (cancel hp hdv)
  have hdv' := haux M hm hmz (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw [mul_assoc] at hdv'
  obtain ⟨T, hT, rfl⟩ := divide_line hP (by decide) hU
    ((hp.dvd_or_dvd (cancel hp hdv')).resolve_right hnm)
  exact ⟨T, hT, (mul_assoc _ _ _).symm⟩

/-- The surviving obstruction has both independent first derivatives of the
binary quintic concentrated in the first jet of the same projective point. -/
def TangentPolar (F P : Polynomial) : Prop :=
  ∃ (p v : Point) (S T : Polynomial), p ≠ 0 ∧ eval p P = 0 ∧ (∀ c : ℂ, v ≠ c • p) ∧
    S.IsHomogeneous 1 ∧ T.IsHomogeneous 1 ∧
      Lifts F 3 (P * P * S) p ∧
      ∀ A : Polynomial, A.IsHomogeneous 4 →
        pairing F (P * P * T * A) = tangentEval p v A

theorem bound_or_tangent {F P : Polynomial} (hF : Septic F)
    (hr : middleRank F = 9) (hP : P.IsHomogeneous 1) (hp : Prime P)
    (hq : Apolar F 3 (P * P * P)) (hk : ∀ Q, Apolar F 3 Q → P ∣ Q)
    (hw : ∀ d, Prime d → d ∣ P * P * P → Wide F d) :
    RankLE F 17 ∨ TangentPolar F P := by
  by_cases he : TangentPolar F P
  · exact Or.inr he
  left
  have hw' := hw P hp (dvd_mul_left _ _)
  apply component_bound hF hq (mul_ne_zero (mul_ne_zero hp.ne_zero hp.ne_zero) hp.ne_zero) hp hk hw
  intro p hn hb
  obtain ⟨E, hE⟩ : ∃ E, Lifts F 3 E p := (lift_iff (pairing F) 3 4 p).mpr hb
  by_cases hd : P ∣ E
  · right
    by_cases hs : ∃ A B, Apolar F 4 A ∧ Apolar F 4 B ∧
        ∃ i j, SimpleQuarticBase.minor p i j B A ≠ 0
    · exact Or.inl hs
    push_neg at hs
    obtain ⟨v, hv, ht⟩ := common_direction (F := F) hn (fun A B ha hb' => hs B A hb' ha)
    obtain ⟨D, hD, hd'⟩ := (tangent_lift_iff F p v).mpr ht
    have hz : eval p P = 0 := by
      have hz' := hb _ (hq.1.mul hP) (by
        intro N hN
        rw [mul_comm N, mul_assoc]
        exact hq.2 _ (hP.mul hN))
      rw [map_mul, map_mul, map_mul] at hz'
      by_contra h
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h h) h) h hz'
    obtain ⟨S, hS, rfl⟩ := pure_lift hr hP hp hq hw' hz hE hd
    obtain ⟨T, hT, rfl⟩ := tangent_lift hr hP hp hq hw' hz hn hS hE hD hd'
    exact (he ⟨p, v, S, T, hn, hz, hv, hS, hT, hE, hd'⟩).elim
  exact Or.inl ⟨E, hE, hd⟩

end TernarySeptic.Triple
end
