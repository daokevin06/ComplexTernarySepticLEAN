import TernarySeptic.Sections
import TernarySeptic.ReducedQuartic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 140000

noncomputable section
namespace TernarySeptic
open MvPolynomial

/-- At each base point two apolar quartics have independent gradients. -/
def SimpleQuarticBase (F : Polynomial) : Prop :=
  ∀ p : Fin 3 → ℂ, p ≠ 0 → IsBasePoint (pairing F) 3 4 p →
    ∃ A B : Polynomial, Apolar F 4 A ∧ Apolar F 4 B ∧
      ∃ i j : Fin 3, eval p (pderiv i A * pderiv j B - pderiv j A * pderiv i B) ≠ 0

namespace SimpleQuarticBase

def minor (p : Fin 3 → ℂ) (i j : Fin 3) (A : Polynomial) :
    Polynomial →ₗ[ℂ] ℂ where
  toFun B := eval p (pderiv i A * pderiv j B - pderiv j A * pderiv i B)
  map_add' B D := by
    simp only [map_add, map_sub, map_mul]
    ring
  map_smul' c B := by
    change eval p (pderiv i A * pderiv j (c • B) - pderiv j A * pderiv i (c • B)) =
      c * eval p (pderiv i A * pderiv j B - pderiv j A * pderiv i B)
    simp only [MvPolynomial.smul_eq_C_mul, pderiv_C_mul, map_sub, map_mul, eval_C]
    ring

theorem avoid_tests {ι : Type} [Finite ι] {F : Polynomial} {b : ℕ}
    (L : ι → Polynomial →ₗ[ℂ] ℂ)
    (h : ∀ x, ∃ B, Apolar F b B ∧ L x B ≠ 0) :
    ∃ B, Apolar F b B ∧ ∀ x, L x B ≠ 0 := by
  let W := LinearMap.ker (contraction (pairing F) b (7 - b))
  let e (x : ι) := (L x).comp (homogeneousSubmodule (Fin 3) ℂ b).subtype
  have hex (x : ι) : ∃ B ∈ W, e x B ≠ 0 := by
    obtain ⟨B, hb, hn⟩ := h x
    refine ⟨⟨B, hb.1⟩, LinearMap.mem_ker.mpr ?_, hn⟩
    apply LinearMap.ext
    intro D
    exact hb.2 D.val D.property
  obtain ⟨B, hb, he⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (K := ℂ) (M := Forms b) (ι := ι) W e hex
  refine ⟨B.val, ⟨B.property, ?_⟩, he⟩
  intro D hd
  exact LinearMap.congr_fun (LinearMap.mem_ker.mp hb) (⟨D, hd⟩ : Forms (7 - b))

theorem exceptions {ι : Type} [Finite ι]
    (L : ι → Polynomial →ₗ[ℂ] ℂ) (A D : Polynomial)
    (h : ∀ i, L i A ≠ 0 ∨ L i D ≠ 0) :
    ∃ u : Finset ℂ, ∀ t ∉ u, ∀ i, L i (A + C t * D) ≠ 0 := by
  classical
  let s := Set.finite_range (fun i => -L i A / L i D)
  refine ⟨s.toFinset, ?_⟩
  intro t ht i hz
  rw [map_add, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul] at hz
  by_cases hd : L i D = 0
  · rw [hd, mul_zero, add_zero] at hz
    exact (h i).elim (fun hn => hn hz) (fun hn => hn hd)
  apply ht
  exact s.mem_toFinset.mpr ⟨i, ((eq_div_iff hd).mpr (eq_neg_of_add_eq_zero_right hz)).symm⟩

private theorem squarefree_tests {ι : Type} [Finite ι] {F : Polynomial}
    (L : ι → Polynomial →ₗ[ℂ] ℂ)
    (h : ∀ x, ∃ B, Apolar F 4 B ∧ L x B ≠ 0) :
    ∃ q, Apolar F 4 q ∧ Squarefree q ∧ ∀ x, L x q ≠ 0 := by
  obtain ⟨q, hq, hs⟩ := exists_reduced_apolar_quartic F
  by_cases hgood : ∀ x, L x q ≠ 0
  · exact ⟨q, hq, hs, hgood⟩
  push_neg at hgood
  obtain ⟨x, hx⟩ := hgood
  obtain ⟨R, hR, hn⟩ := avoid_tests L h
  have hi : ∀ c : ℂ, R ≠ C c * q := by
    intro c hc
    apply hn x
    rw [hc, ← MvPolynomial.smul_eq_C_mul, map_smul, hx, smul_zero]
  obtain ⟨i, hi⟩ := exists_wronskian hs.ne_zero hi
  have hb := pencil_squarefree hi (fun D hd _ => hs D hd)
  obtain ⟨u, hu⟩ := exceptions L q R (fun y => Or.inr (hn y))
  obtain ⟨t, ht⟩ := (hb.union u.finite_toSet).exists_notMem
  exact ⟨_, hq.pencil hR t, Classical.byContradiction (fun he => ht (Or.inl he)),
    hu _ (fun he => ht (Or.inr he))⟩

private theorem first_equation {F : Polynomial} (hs : SimpleQuarticBase F)
    (u : Finset (Fin 3 → ℂ))
    (hu : ∀ p ∈ u, p ≠ 0 ∧ IsBasePoint (pairing F) 3 4 p) :
    ∃ q, Apolar F 4 q ∧ Squarefree q ∧
      ∀ p : u, ∃ A, Apolar F 4 A ∧ ∃ i j, minor p.val i j q A ≠ 0 := by
  choose A B ha hb i j ht using fun p : u => hs p.val (hu p.val p.property).1
    (hu p.val p.property).2
  let L (p : u) := minor p.val (i p) (j p) (A p)
  obtain ⟨q, hq, hsq, hg⟩ := squarefree_tests (F := F) L (fun p => ⟨B p, hb p, ht p⟩)
  refine ⟨q, hq, hsq, fun p => ⟨A p, ha p, j p, i p, ?_⟩⟩
  intro h
  apply hg p
  change eval p.val (pderiv (i p) (A p) * pderiv (j p) q -
    pderiv (j p) (A p) * pderiv (i p) q) = 0
  rw [mul_comm, mul_comm (pderiv (j p) (A p))]
  exact h

theorem second_equation {F q : Polynomial} {a b : ℕ}
    (haq : 1 ≤ a) (hbq : 4 ≤ b)
    (hq : Apolar F a q) (hs : Squarefree q)
    (u : Finset (Fin 3 → ℂ))
    (hcover : ∀ p : Fin 3 → ℂ, p ≠ 0 → eval p q = 0 → IsBasePoint (pairing F) (7 - b) b p →
      ∃ v ∈ u, ∃ c : ℂ, c ≠ 0 ∧ p = c • v)
    (htest : ∀ p : u, ∃ A, Apolar F b A ∧ ∃ i j, minor p.val i j q A ≠ 0) :
    ∃ R, Apolar F b R ∧ R ≠ 0 ∧
      ∀ p : Fin 3 → ℂ, p ≠ 0 → eval p q = 0 → eval p R = 0 →
      ∃ i j : Fin 3, eval p (pderiv i q * pderiv j R - pderiv j q * pderiv i R) ≠ 0 := by
  classical
  obtain ⟨A, ha, hcop⟩ := exists_coprime_apolar F hs.ne_zero b hbq
  have han : A ≠ 0 := by
    intro h
    have hu := hcop (dvd_refl q) (show q ∣ A by simp [h])
    have he := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [hq.1.totalDegree hs.ne_zero] at he
    omega
  obtain ⟨v, _, hsing⟩ := finite_projective_singular haq hq.1 hs
  obtain ⟨w, _, hinter⟩ := finite_projective_intersection hq.1 ha.1 hs.ne_zero han hcop
  have hnon : ∃ y : Fin 3 → ℂ, eval y A ≠ 0 := by
    by_contra! hz
    exact han (MvPolynomial.funext_iff.mpr (fun y => (hz y).trans (map_zero _).symm))
  obtain ⟨y, hy⟩ := hnon
  let z := (insert y (v ∪ w)).filter (fun p => ¬ IsBasePoint (pairing F) (7 - b) b p)
  have hz (p : z) : ∃ B, Apolar F b B ∧ eval p.val B ≠ 0 := by
    have h := (Finset.mem_filter.mp p.property).2
    unfold IsBasePoint at h
    push_neg at h
    obtain ⟨B, hb, hf, hne⟩ := h
    refine ⟨B, ⟨hb, ?_⟩, hne⟩
    intro D hd
    rw [mul_comm]
    exact hf D hd
  choose U hu i j hU using htest
  let L (p : u) := minor p.val (i p) (j p) q
  let T : (↥u ⊕ ↥z) → Polynomial →ₗ[ℂ] ℂ :=
    Sum.elim L (fun p => (aeval (R := ℂ) p.val).toLinearMap)
  have hex : ∀ k, ∃ B, Apolar F b B ∧ T k B ≠ 0 := by
    rintro (p | p)
    · exact ⟨U p, hu p, hU p⟩
    · exact hz p
  obtain ⟨B, hb, hB⟩ := avoid_tests T hex
  have hBz (p : Fin 3 → ℂ) (hp : p ∈ z) : eval p B ≠ 0 := hB (.inr ⟨p, hp⟩)
  have hL : ∀ p, L p A ≠ 0 ∨ L p (B - A) ≠ 0 := by
    intro p
    by_cases h : L p A = 0
    · right
      rw [map_sub, h, sub_zero]
      exact hB (.inl p)
    exact Or.inl h
  obtain ⟨bad, hbad⟩ := exceptions L A (B - A) hL
  obtain ⟨t, ht, htz, htr⟩ := choose_parameter_avoiding bad q A B z hBz
  let R := A + C t * (B - A)
  have hr : Apolar F b R := by
    apply ha.pencil
    refine ⟨hb.1.sub ha.1, ?_⟩
    intro D hd
    rw [sub_mul, map_sub, hb.2 D hd, ha.2 D hd, sub_self]
  have hbase (p : Fin 3 → ℂ) (hp : IsBasePoint (pairing F) (7 - b) b p) : eval p A = 0 := by
    apply hp A ha.1
    intro D hd
    rw [mul_comm]
    exact ha.2 D hd
  refine ⟨R, hr, ?_, ?_⟩
  · intro e
    have hyz : y ∈ z := Finset.mem_filter.mpr
      ⟨Finset.mem_insert_self _ _, fun h => hy (hbase y h)⟩
    have hn : eval y R ≠ 0 := htz y hyz
    exact hn (by rw [e, map_zero])
  intro p hp hpq hpr
  by_cases h : IsBasePoint (pairing F) (7 - b) b p
  · obtain ⟨x, hx, c, hc, rfl⟩ := hcover p hp hpq h
    let k : u := ⟨x, hx⟩
    refine ⟨i k, j k, ?_⟩
    have hd := ((homogeneous_pderiv haq hq.1 (i k)).mul
      (homogeneous_pderiv (show 1 ≤ b by omega) hr.1 (j k))).sub
        ((homogeneous_pderiv haq hq.1 (j k)).mul
          (homogeneous_pderiv (show 1 ≤ b by omega) hr.1 (i k)))
    rw [eval_smul_of_homogeneous hd]
    exact mul_ne_zero (pow_ne_zero _ hc) (hbad t ht k)
  have hn (x : Fin 3 → ℂ) (c : ℂ) (he : p = c • x) : ¬ IsBasePoint (pairing F) (7 - b) b x := by
    intro hx
    apply h
    intro D hd hf
    rw [he, eval_smul_of_homogeneous hd, hx _ hd hf, mul_zero]
  apply htr p hpq hpr
  · by_contra! hsingular
    obtain ⟨x, hx, c, hc, he⟩ := hsing p hp hpq hsingular
    have hxz : x ∈ z := Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hx), hn x c he⟩
    rw [he, eval_smul_of_homogeneous hr.1] at hpr
    exact mul_ne_zero (pow_ne_zero _ hc) (htz x hxz) hpr
  · intro hpa
    obtain ⟨x, hx, c, hc, he⟩ := hinter p hp hpq hpa
    have hxz : x ∈ z := Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hx), hn x c he⟩
    rw [he, eval_smul_of_homogeneous hb.1]
    exact mul_ne_zero (pow_ne_zero _ hc) (hBz x hxz)

end SimpleQuarticBase

/-- A finite apolar quartic base consisting only of simple points allows
two apolar quartics to cut a transverse complete intersection. -/
theorem rankLE_of_simple_quartic_base {F : Polynomial} (hF : Septic F)
    (hs : SimpleQuarticBase F) : RankLE F 16 := by
  obtain ⟨u, hu, hcover⟩ := finite_projective_base (pairing F) 3 4 (by decide) (by decide)
  obtain ⟨q, hq, hsq, htest⟩ := SimpleQuarticBase.first_equation hs u hu
  obtain ⟨R, hr, hn, htr⟩ :=
    SimpleQuarticBase.second_equation (a := 4) (b := 4) (by decide) (by decide) hq hsq u
      (fun p hp _ => hcover p hp) htest
  have hc := coprime_of_transverse hsq.ne_zero htr
  exact rankLE_of_radical_pair hF (by decide : 1 ≤ 4) (by decide : 1 ≤ 4) rfl
    hq.1 hr.1 hsq.ne_zero hn hc (radical_of_transverse hq.1 hr.1 hc htr) hq.2 hr.2

end TernarySeptic
end
