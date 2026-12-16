import Mathlib
import P.TranscendenceValuations.ProjectiveLineMaps.EvalEvalBivariate
import P.TranscendenceValuations.ProjectiveLineMaps.MvPolynomialIdeal

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

open Polynomial

variable {L : Type} [Field L]

namespace C

noncomputable def submoduleInProof_581 {W : Type*} [AddCommGroup W] [Module L W] (submoduleInProof : L[X][X])
    (psImpl : W →ₗ[L] L[X][X]) (r s : ℕ) : (W × submoduleInProof_341 (L := L) r s) →ₗ[L] L[X][X] :=
  psImpl.comp (LinearMap.fst L W (submoduleInProof_341 r s)) - (LinearMap.mulLeft L submoduleInProof).comp
    ((submoduleInProof_341 r s).subtype.comp (LinearMap.snd L W (submoduleInProof_341 r s)))

theorem submoduleInProof_606 {W : Type*} [AddCommGroup W] [Module L W] (submoduleInProof : L[X][X])
    (psImpl : W →ₗ[L] L[X][X]) (r s : ℕ) (x : W × submoduleInProof_341 (L := L) r s) :
    submoduleInProof_581 submoduleInProof psImpl r s x = psImpl x.1 - submoduleInProof * (x.2 : L[X][X]) := rfl

noncomputable def toFunMapAdd_6 : L[X] →ₗ[L] L[X][X] where
  toFun u := C u
  map_add' u v := map_add C u v
  map_smul' c u := by simp [Polynomial.smul_C]

noncomputable def submoduleInProof_620 (G : L[X][X]) (r s n : ℕ) :
    (submoduleInProof_341 (L := L) r s × degreeLT L n) →ₗ[L] L[X][X] :=
  (LinearMap.mulRight L G).comp ((submoduleInProof_341 r s).subtype.comp (LinearMap.fst L _ _)) -
    toFunMapAdd_6.comp ((degreeLT L n).subtype.comp (LinearMap.snd L _ _))

theorem degreeLTSubmodule (G : L[X][X]) (r s n : ℕ) (c : submoduleInProof_341 (L := L) r s × degreeLT L n) :
    submoduleInProof_620 G r s n c = (c.1 : L[X][X]) * G - C (c.2 : L[X]) := rfl

noncomputable def tensorProductProductMap (submoduleInProof : L[X][X]) (r s : ℕ) : submoduleInProof_341 (L := L) r s →ₗ[L] L[X][X] :=
  (LinearMap.mulLeft L submoduleInProof).comp (submoduleInProof_341 r s).subtype

theorem submoduleInProof_530 (submoduleInProof : L[X][X]) (r s : ℕ) (R : submoduleInProof_341 (L := L) r s) :
    tensorProductProductMap submoduleInProof r s R = submoduleInProof * (R : L[X][X]) := rfl

end C

theorem MvPolynomialAlgebraicNumbers {submoduleInProof : L[X][X]} (submoduleInProof_682 : submoduleInProof ≠ 0) {p q : ℕ} (hp : mvPolynomialLeOne submoduleInProof ≤ p) (hq : natDegreeInProof_2 submoduleInProof ≤ q)
    {W : Type*} [AddCommGroup W] [Module L W] (psImpl : W →ₗ[L] L[X][X])
    (hps : ∀ c, psImpl c ∈ box p q)
    (hW : (p + 1) * (q + 1) - (p + 1 - mvPolynomialLeOne submoduleInProof) * (q + 1 - natDegreeInProof_2 submoduleInProof) < Module.finrank L W) :
    ∃ c, c ≠ 0 ∧ submoduleInProof ∣ psImpl c := by
  classical
  set a := mvPolynomialLeOne submoduleInProof
  set b := natDegreeInProof_2 submoduleInProof
  have hmem : ∀ x : W × ProjectiveLineDynamics.C.submoduleInProof_341 (L := L) (p - a) (q - b),
      psImpl x.1 - submoduleInProof * (x.2 : L[X][X]) ∈ ProjectiveLineDynamics.C.submoduleInProof_341 (L := L) p q := by
    intro x
    have h1 := ProjectiveLineDynamics.C.mulMemBox (p := a) (q := b) ⟨le_rfl, le_rfl⟩
      (ProjectiveLineDynamics.C.submoduleIffBox.mp x.2.2)
    have h2 := ProjectiveLineDynamics.C.boxInclusion (L := L) (by omega : a + (p - a) ≤ p) (by omega : b + (q - b) ≤ q) h1
    exact (ProjectiveLineDynamics.C.submoduleInProof_341 p q).sub_mem (hps x.1) h2
  obtain ⟨T, hT⟩ : ∃ T : (W × ProjectiveLineDynamics.C.submoduleInProof_341 (L := L) (p - a) (q - b)) →ₗ[L]
      ProjectiveLineDynamics.C.submoduleInProof_341 (L := L) p q, ∀ x, (T x : L[X][X]) = psImpl x.1 - submoduleInProof * (x.2 : L[X][X]) :=
    ⟨LinearMap.codRestrict _ (ProjectiveLineDynamics.C.submoduleInProof_581 submoduleInProof psImpl (p - a) (q - b)) hmem, fun x => rfl⟩
  have hpos : 0 < Module.finrank L W := lt_of_le_of_lt (Nat.zero_le _) hW
  have : FiniteDimensional L W := Module.finite_of_finrank_pos hpos
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hle : Module.finrank L (LinearMap.range T) ≤ (p + 1) * (q + 1) := by
    rw [← ProjectiveLineDynamics.addSubgroupToAffine (L := L) p q]
    exact Submodule.finrank_le _
  rw [Module.finrank_prod, ProjectiveLineDynamics.addSubgroupToAffine] at hrn
  have hkerImpl : 0 < Module.finrank L (LinearMap.ker T) := by
    have e : p - a + 1 = p + 1 - a := by omega
    have e' : q - b + 1 = q + 1 - b := by omega
    rw [e, e'] at hrn
    generalize Module.finrank L (LinearMap.ker T) = K at hrn ⊢
    generalize Module.finrank L (LinearMap.range T) = subringPadicAlgCl at hrn hle
    generalize Module.finrank L W = F at hrn hW
    generalize (p + 1) * (q + 1) = X at hle hW
    generalize (p + 1 - a) * (q + 1 - b) = Y at hrn hW
    omega
  have hNeInProof : LinearMap.ker T ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hkerImpl
    exact lt_irrefl 0 hkerImpl
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeInProof
  rw [LinearMap.mem_ker] at hx
  have hx' : psImpl x.1 - submoduleInProof * (x.2 : L[X][X]) = 0 := by
    have := congrArg Subtype.val hx
    rw [hT] at this
    simpa using this
  refine ⟨x.1, ?_, ⟨x.2, sub_eq_zero.mp hx'⟩⟩
  intro h1
  apply hx0
  have h2 : submoduleInProof * (x.2 : L[X][X]) = 0 := by
    rw [h1, map_zero, zero_sub, neg_eq_zero] at hx'
    exact hx'
  have h3 : (x.2 : L[X][X]) = 0 := (mul_eq_zero.mp h2).resolve_left submoduleInProof_682
  exact Prod.ext h1 (Subtype.ext h3)

namespace C

theorem cardBound_266 {m : ℕ} {submoduleInProof : L[X][X]} (submoduleInProof_682 : IrreducibleSubmoduleCondition m submoduleInProof) (Z : Finset (L × L))
    (hZImpl : ∀ z ∈ Z, z ∈ polynomialEvalEval submoduleInProof) (S : Finset L) (hS : ∀ z ∈ Z, z.1 ∈ S) :
    Z.card ≤ S.card * natDegreeInProof_2 submoduleInProof := by
  classical
  calc Z.card ≤ natDegreeInProof_2 submoduleInProof * (Z.image Prod.fst).card := by
        apply Finset.card_le_mul_card_image
        intro x _
        have : ((Z.filter fun z => z.1 = x).image Prod.snd).card =
            (Z.filter fun z => z.1 = x).card := by
          apply Finset.card_image_of_injOn
          intro z1Impl hz1Impl z2Impl hz2 h
          rw [Finset.mem_coe, Finset.mem_filter] at hz1Impl hz2
          exact Prod.ext (hz1Impl.2.trans hz2.2.symm) h
        rw [← this]
        apply ProjectiveLineDynamics.C.univLeCard submoduleInProof_682 x
        intro y hy
        simp only [Finset.mem_image, Finset.mem_filter] at hy
        obtain ⟨z, ⟨hz, hzx⟩, rfl⟩ := hy
        subst hzx
        exact hZImpl z hz
    _ ≤ natDegreeInProof_2 submoduleInProof * S.card := by
        apply Nat.mul_le_mul_left
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_image] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        exact hS z hz
    _ = S.card * natDegreeInProof_2 submoduleInProof := Nat.mul_comm _ _

end C

theorem C2Impl {m : ℕ} {submoduleInProof : L[X][X]} (submoduleInProof_682 : IrreducibleSubmoduleCondition m submoduleInProof) {p q : ℕ} {G : L[X][X]}
    (hG : G ∈ box p q) (hdvd : ¬ submoduleInProof ∣ G) (Z : Finset (L × L))
    (hZImpl : ∀ z ∈ Z, z ∈ polynomialEvalEval submoduleInProof ∧ z ∈ polynomialEvalEval G) : Z.card ≤ m ^ 2 * (p + q) := by
  classical
  have ha1Impl := submoduleInProof_682.2.1
  have ham := submoduleInProof_682.2.2.1
  have hb1 := submoduleInProof_682.2.2.2.1
  have hbmImpl := submoduleInProof_682.2.2.2.2
  have hm : 1 ≤ m := ha1Impl.trans ham
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    set g := G.coeff 0 with hgdef
    have hG0Impl : G = C g := eq_C_of_natDegree_le_zero hG.2
    have hg : g ≠ 0 := by
      intro h
      apply hdvd
      rw [hG0Impl, h, C_0]
      exact dvd_zero _
    have hNatDegreeMapOfLeadingCoeffNeZero : g.natDegree ≤ p := by
      have := hG.1
      rw [hG0Impl] at this
      unfold mvPolynomialLeOne at this
      rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective] at this
      exact this
    have h1 := ProjectiveLineDynamics.C.cardBound_266 submoduleInProof_682 Z (fun z hz => (hZImpl z hz).1) g.roots.toFinset (by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
      have := (hZImpl z hz).2
      change G.evalEval z.1 z.2 = 0 at this
      rw [hG0Impl, evalEval_C] at this
      exact this)
    have h2 : g.roots.toFinset.card ≤ p :=
      ((Multiset.toFinset_card_le _).trans (card_roots' g)).trans hNatDegreeMapOfLeadingCoeffNeZero
    calc Z.card ≤ _ := h1
      _ ≤ p * m := Nat.mul_le_mul h2 hbmImpl
      _ ≤ m ^ 2 * (p + 0) := by
          rw [add_zero]
          nlinarith [Nat.mul_le_mul_left (p * m) hm]
  · set a := mvPolynomialLeOne submoduleInProof with mvPowerSeriesSlice
    set b := natDegreeInProof_2 submoduleInProof with hcposInProof_3
    set n := p * b + a * q with hn
    have hpn : p ≤ n := le_trans (Nat.le_mul_of_pos_right p hb1) (Nat.le_add_right _ _)
    have han : a ≤ n := le_trans (Nat.le_mul_of_pos_right a hq) (Nat.le_add_left _ _)
    obtain ⟨psImpl, hSubmoduleDegreeLT⟩ : ∃ psImpl : (ProjectiveLineDynamics.C.submoduleInProof_341 (L := L) (n - p) (b - 1) × degreeLT L (n + 1))
        →ₗ[L] L[X][X], ∀ c, psImpl c = (c.1 : L[X][X]) * G - C (c.2 : L[X]) :=
      ⟨ProjectiveLineDynamics.C.submoduleInProof_620 G (n - p) (b - 1) (n + 1), fun c => rfl⟩
    have hps : ∀ c, psImpl c ∈ box n (q + b - 1) := by
      intro c
      rw [hSubmoduleDegreeLT]
      have h1 : (c.1 : L[X][X]) * G ∈ box n (q + b - 1) := by
        have := ProjectiveLineDynamics.C.mulMemBox (ProjectiveLineDynamics.C.submoduleIffBox.mp c.1.2) hG
        exact ProjectiveLineDynamics.C.boxInclusion (by omega) (by omega) this
      have h2 : (C (c.2 : L[X]) : L[X][X]) ∈ box n (q + b - 1) := by
        have := ProjectiveLineDynamics.C.boxMembership_3 (ProjectiveLineDynamics.C.natDegreeLeP c.2.2)
        exact ProjectiveLineDynamics.C.boxInclusion le_rfl (Nat.zero_le _) this
      exact (ProjectiveLineDynamics.C.submoduleInProof_341 n (q + b - 1)).sub_mem h1 h2
    have hfW : Module.finrank L (ProjectiveLineDynamics.C.submoduleInProof_341 (L := L) (n - p) (b - 1) × degreeLT L (n + 1)) =
        (n - p + 1) * (b - 1 + 1) + (n + 1) := by
      rw [Module.finrank_prod, ProjectiveLineDynamics.addSubgroupToAffine, (Polynomial.degreeLTEquiv L (n + 1)).finrank_eq,
        Module.finrank_fin_fun]
    have hW : (n + 1) * (q + b - 1 + 1) - (n + 1 - a) * (q + b - 1 + 1 - b) <
        Module.finrank L (ProjectiveLineDynamics.C.submoduleInProof_341 (L := L) (n - p) (b - 1) × degreeLT L (n + 1)) := by
      rw [hfW]
      have e1 : q + b - 1 + 1 = q + b := by omega
      have e2 : q + b - b = q := by omega
      have e3Impl : b - 1 + 1 = b := by omega
      rw [e1, e2, e3Impl]
      have hle : (n + 1 - a) * q ≤ (n + 1) * (q + b) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_add_right _ _)
      have ha' : a ≤ n + 1 := by omega
      have hnz : (n : ℤ) = p * b + a * q := by rw [hn]; push_cast; ring
      zify [hle, ha', hpn]
      nlinarith [hnz]
    obtain ⟨c, hc0, hc⟩ := ProjectiveLineDynamics.MvPolynomialAlgebraicNumbers (ProjectiveLineDynamics.C.IrreducibleSubmoduleCondition.lamNeZero submoduleInProof_682) (p := n) (q := q + b - 1) han (by omega) psImpl hps hW
    rw [hSubmoduleDegreeLT] at hc
    have hR : (c.2 : L[X]) ≠ 0 := by
      intro hR0Impl
      apply hc0
      have hP : (c.1 : L[X][X]) = 0 := by
        rw [hR0Impl, C_0, sub_zero] at hc
        have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp submoduleInProof_682.1
        rcases hprime.dvd_or_dvd hc with h | h
        · obtain ⟨S, hS⟩ := h
          by_contra hNeInProof
          have hS0 : S ≠ 0 := by
            rintro rfl
            rw [mul_zero] at hS
            exact hNeInProof hS
          have := (ProjectiveLineDynamics.C.submoduleIffBox.mp c.1.2).2
          rw [hS, ProjectiveLineDynamics.C.mulEqAdd_16 (ProjectiveLineDynamics.C.IrreducibleSubmoduleCondition.lamNeZero submoduleInProof_682) hS0] at this
          omega
        · exact absurd h hdvd
      exact Prod.ext (Subtype.ext (by simpa using hP)) (Subtype.ext (by simpa using hR0Impl))
    have hroots : ∀ z ∈ Z, z.1 ∈ (c.2 : L[X]).roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hR, IsRoot.def]
      have h1 := evalEval_dvd z.1 z.2 hc
      have hSubmoduleIdentity_157 : submoduleInProof.evalEval z.1 z.2 = 0 := (hZImpl z hz).1
      have mvPolynomialEval_42 : G.evalEval z.1 z.2 = 0 := (hZImpl z hz).2
      rw [hSubmoduleIdentity_157, zero_dvd_iff, evalEval_sub, evalEval_mul, evalEval_C, mvPolynomialEval_42, mul_zero, zero_sub,
        neg_eq_zero] at h1
      exact h1
    have hcard := ProjectiveLineDynamics.C.cardBound_266 submoduleInProof_682 Z (fun z hz => (hZImpl z hz).1) _ hroots
    have hrc : (c.2 : L[X]).roots.toFinset.card ≤ n :=
      ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans
        (ProjectiveLineDynamics.C.natDegreeLeP c.2.2)
    calc Z.card ≤ _ := hcard
      _ ≤ n * b := Nat.mul_le_mul_right _ hrc
      _ = p * (b * b) + q * (a * b) := by rw [hn]; ring
      _ ≤ p * (m * m) + q * (m * m) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hbmImpl hbmImpl))
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul ham hbmImpl))
      _ = m ^ 2 * (p + q) := by ring

namespace C

noncomputable def derivationInProof_24 (Z : Set (L × L)) : L[X][X] →ₗ[L] (Z → L) where
  toFun G := fun z => G.evalEval z.1.1 z.1.2
  map_add' := by
    intro G H
    funext z
    exact evalEval_add _ _ G H
  map_smul' := by
    intro c G
    funext z
    simp [evalEval_smul]

theorem derivationEqEvalEval (Z : Set (L × L)) (G : L[X][X]) (z : Z) :
    derivationInProof_24 Z G z = G.evalEval z.1.1 z.1.2 := rfl

noncomputable def submoduleInProof_413 (Z : Set (L × L)) (p q : ℕ) : Submodule L (Z → L) :=
  (submoduleInProof_341 p q).map (derivationInProof_24 Z)

end C

theorem fEqFinrank {m k : ℕ} {submoduleInProof : L[X][X]} (submoduleInProof_682 : IrreducibleSubmoduleCondition m submoduleInProof) {Z : Set (L × L)}
    (hZImpl : Z ⊆ polynomialEvalEval submoduleInProof) (SubmoduleMatrixCondition_2 : Finset (L × L)) (hZ1 : (SubmoduleMatrixCondition_2 : Set (L × L)) ⊆ Z)
    (hcard : 2 * m ^ 2 * k < SubmoduleMatrixCondition_2.card) (hk : m ≤ k) :
    (∀ f ∈ C.submoduleInProof_413 Z k k, (∀ z : Z, (z : L × L) ∈ SubmoduleMatrixCondition_2 → f z = 0) → f = 0) ∧
      Module.finrank L (C.submoduleInProof_413 Z k k) = (mvPolynomialLeOne submoduleInProof + natDegreeInProof_2 submoduleInProof) * (k + 1) - mvPolynomialLeOne submoduleInProof * natDegreeInProof_2 submoduleInProof := by
  classical
  have hSubmoduleEqBy_53 : ∀ G : L[X][X], G ∈ box k k → (∀ z ∈ SubmoduleMatrixCondition_2, z ∈ polynomialEvalEval G) → submoduleInProof ∣ G := by
    intro G hG h0
    by_contra hnd
    have h1 := ProjectiveLineDynamics.C2Impl submoduleInProof_682 hG hnd SubmoduleMatrixCondition_2 (fun z hz => ⟨hZImpl (hZ1 hz), h0 z hz⟩)
    have h2 : SubmoduleMatrixCondition_2.card ≤ 2 * m ^ 2 * k := by
      calc SubmoduleMatrixCondition_2.card ≤ m ^ 2 * (k + k) := h1
        _ = 2 * m ^ 2 * k := by ring
    exact absurd hcard (not_lt.mpr h2)
  have hvan : ∀ G : L[X][X], submoduleInProof ∣ G → ∀ z ∈ Z, z ∈ polynomialEvalEval G := by
    intro G hG z hz
    obtain ⟨R, rfl⟩ := hG
    show Polynomial.evalEval z.1 z.2 (submoduleInProof * R) = 0
    have h := hZImpl hz
    change submoduleInProof.evalEval z.1 z.2 = 0 at h
    rw [evalEval_mul, h, zero_mul]
  refine ⟨?_, ?_⟩
  · intro f hf h0
    obtain ⟨G, hG, rfl⟩ := Submodule.mem_map.mp hf
    have hd := hSubmoduleEqBy_53 G hG (fun z hz => h0 ⟨z, hZ1 hz⟩ hz)
    funext z
    exact hvan G hd z z.2
  · set a := mvPolynomialLeOne submoduleInProof
    set b := natDegreeInProof_2 submoduleInProof
    have hak : a ≤ k := submoduleInProof_682.2.2.1.trans hk
    have hbkImpl : b ≤ k := submoduleInProof_682.2.2.2.2.trans hk
    obtain ⟨T, hT, hrange⟩ : ∃ T : ProjectiveLineDynamics.C.submoduleInProof_341 (L := L) k k →ₗ[L] (Z → L),
        (∀ G, T G = ProjectiveLineDynamics.C.derivationInProof_24 Z (G : L[X][X])) ∧ LinearMap.range T = ProjectiveLineDynamics.C.submoduleInProof_413 Z k k :=
      ⟨(ProjectiveLineDynamics.C.derivationInProof_24 Z).comp (ProjectiveLineDynamics.C.submoduleInProof_341 k k).subtype, fun G => rfl, by
        rw [LinearMap.range_comp, Submodule.range_subtype]
        rfl⟩
    have hmem : ∀ R : ProjectiveLineDynamics.C.submoduleInProof_341 (L := L) (k - a) (k - b),
        submoduleInProof * (R : L[X][X]) ∈ ProjectiveLineDynamics.C.submoduleInProof_341 (L := L) k k := by
      intro R
      have := ProjectiveLineDynamics.C.mulMemBox (p := a) (q := b) ⟨le_rfl, le_rfl⟩ (ProjectiveLineDynamics.C.submoduleIffBox.mp R.2)
      exact ProjectiveLineDynamics.C.boxInclusion (by omega) (by omega) this
    obtain ⟨M, hM⟩ : ∃ M : ProjectiveLineDynamics.C.submoduleInProof_341 (L := L) (k - a) (k - b) →ₗ[L]
        ProjectiveLineDynamics.C.submoduleInProof_341 (L := L) k k, ∀ R, (M R : L[X][X]) = submoduleInProof * (R : L[X][X]) :=
      ⟨LinearMap.codRestrict _ (ProjectiveLineDynamics.C.tensorProductProductMap submoduleInProof (k - a) (k - b)) hmem, fun R => rfl⟩
    have hInjectiveEqMatrix : Function.Injective M := by
      intro R S h
      have h' : submoduleInProof * (R : L[X][X]) = submoduleInProof * S := by
        rw [← hM, ← hM]
        exact congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel₀ (ProjectiveLineDynamics.C.IrreducibleSubmoduleCondition.lamNeZero submoduleInProof_682) h')
    have hkerImpl : LinearMap.range M = LinearMap.ker T := by
      ext G
      constructor
      · rintro ⟨R, rfl⟩
        rw [LinearMap.mem_ker]
        funext z
        rw [hT]
        exact hvan _ ⟨R, hM R⟩ z z.2
      · intro hG
        rw [LinearMap.mem_ker] at hG
        have hd := hSubmoduleEqBy_53 G (ProjectiveLineDynamics.C.submoduleIffBox.mp G.2) (fun z hz => by
          have := congrFun hG ⟨z, hZ1 hz⟩
          rw [hT] at this
          exact this)
        obtain ⟨R, hR, emptyInProof_10⟩ := ProjectiveLineDynamics.C.gEqSubmodule (ProjectiveLineDynamics.C.IrreducibleSubmoduleCondition.lamNeZero submoduleInProof_682)
          (ProjectiveLineDynamics.C.submoduleIffBox.mp G.2) hd
        exact ⟨⟨R, hR⟩, Subtype.ext (by rw [hM]; exact emptyInProof_10.symm)⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [hrange, ← hkerImpl, LinearMap.finrank_range_of_inj hInjectiveEqMatrix, ProjectiveLineDynamics.addSubgroupToAffine, ProjectiveLineDynamics.addSubgroupToAffine] at hrn
    have hab : a * b ≤ (a + b) * (k + 1) := Nat.mul_le_mul (Nat.le_add_right a b) (by omega)
    zify [hak, hbkImpl] at hrn
    zify [hab]
    linear_combination hrn

end ProjectiveLineDynamics
