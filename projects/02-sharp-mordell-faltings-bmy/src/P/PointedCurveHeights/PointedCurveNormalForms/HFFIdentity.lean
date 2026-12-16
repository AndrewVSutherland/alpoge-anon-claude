import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm
import P.PointedCurveHeights.PointedCurveNormalForms.AdjoinIdentity
import P.PointedCurveHeights.PointedCurveNormalForms.QEqZero
import P.PointedCurveHeights.PointedCurveNormalForms.GEqSupport
import P.PointedCurveHeights.PointedCurveNormalForms.SupportEqZero

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms
open Arithmetic.MilnorWood.GenusImpl MvPolynomial CoeffSingleMulAddNonemptyOfNeEmptyTheory MvPolynomialCoeffCondition_5 InstIsTorsionFreeCharpolyNatDegreeTheory

variable {R : Type} [CommRing R]

private theorem aStrictBound {a b : ℕ} {m : Fin 2 →₀ ℕ} (h : m 0 * a + m 1 * b < a * b) : m 1 < a := by
  by_contra hc
  push Not at hc
  have : a * b ≤ m 1 * b := Nat.mul_le_mul_right b hc
  nlinarith [Nat.zero_le (m 0 * a)]

private theorem supportEqCoeff_11 {a b : ℕ} {G : MvPolynomial (Fin 2) R}
    (hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) G.support) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ G.support) :
    ∑ m' ∈ G.support with m' 0 * a + m' 1 * b = m 0 * a + m 1 * b, G.coeff m' = G.coeff m := by
  refine Finset.sum_eq_single_of_mem m (Finset.mem_filter.2 ⟨hm, rfl⟩) fun m' hm' hNeInProof => ?_
  rw [Finset.mem_filter] at hm'
  exact absurd (hinj hm'.1 hm hm'.2) hNeInProof

private theorem fIdentity_54 {a b : ℕ} {y z : R⸨X⸩} (hab : a.Coprime b) (hy : CoeffCondition_2 a y)
    (hz : CoeffCondition_2 b z) {F F' : MvPolynomial (Fin 2) R} (hF : MvPolynomialAevalCondition_4 a b y z F)
    (hF' : MvPolynomialAevalCondition_4 a b y z F') : F = F' := by
  have key : F - F' = (F - X 1 ^ a + X 0 ^ b) - (F' - X 1 ^ a + X 0 ^ b) := by ring
  have hsupp : ∀ m ∈ (F - F').support, m 1 < a := by
    intro m hm
    rw [key] at hm
    rcases Finset.mem_union.1 (MvPolynomial.support_sub _ _ _ hm) with h | h
    · exact aStrictBound (hF.2 m h)
    · exact aStrictBound (hF'.2 m h)
  have h0 := qEqZero_2 hy hz ((injOnGtAdd hab).mono hsupp)
    (by rw [map_sub, hF.1, hF'.1, sub_zero])
  exact sub_eq_zero.1 h0

private theorem coeffMemS_3 {a b : ℕ} {y z : R⸨X⸩} (hab : a.Coprime b) (hy : CoeffCondition_2 a y)
    (hz : CoeffCondition_2 b z) {F : MvPolynomial (Fin 2) R} (S : Subring R) (hF : MvPolynomialAevalCondition_4 a b y z F)
    (hyS : CoeffCondition_10 (S : Set R) a (a * b) y) (hCoeffMemS : CoeffCondition_10 (S : Set R) b (a * b) z)
    (m : Fin 2 →₀ ℕ) : F.coeff m ∈ S := by
  set L := F - X 1 ^ a + X 0 ^ b with hL
  have hSubmoduleLeM : F = L + X 1 ^ a - X 0 ^ b := by rw [hL]; ring
  have hmonImpl : ∀ m : Fin 2 →₀ ℕ, (∀ n < -((m 0 * a + m 1 * b : ℕ) : ℤ), (y ^ m 0 * z ^ m 1).coeff n = 0) ∧
      (y ^ m 0 * z ^ m 1).coeff (-((m 0 * a + m 1 * b : ℕ) : ℤ)) = 1 ∧
      CoeffCondition_10 (S : Set R) (m 0 * a + m 1 * b) (a * b) (y ^ m 0 * z ^ m 1) := by
    intro m
    have h1 := coeffCondition_6 hy (m 0)
    have h2 := coeffCondition_6 hz (m 1)
    have h12 := FinsumInductionImageSubsetRangeTheory.coeffCondition_2 h1 h2
    exact ⟨h12.2, h12.1, subringSumMem_2 S h1.2 h2.2 (coeffCondition_27 S hy.2 hyS _) (coeffCondition_27 S hz.2 hCoeffMemS _)⟩
  have hComapAlgebraMap : aeval ![y, z] L = y ^ b - z ^ a := by
    rw [hL, map_add, map_sub, hF.1]
    simp only [map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) L.support :=
    (injOnGtAdd hab).mono (fun m hm => aStrictBound (hF.2 m hm))
  have hBallMembership : ∀ k, ∀ m ∈ L.support, a * b - (m 0 * a + m 1 * b) = k → L.coeff m ∈ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro m hm hk
    have hwmImpl : m 0 * a + m 1 * b < a * b := hF.2 m hm
    set w := m 0 * a + m 1 * b with hw
    have hsum := aevalEqSupport_3 y z L (-(w : ℤ))
    rw [← Finset.add_sum_erase _ _ hm, (hmonImpl m).2.1, mul_one, hComapAlgebraMap] at hsum
    have hlhs : (y ^ b - z ^ a).coeff (-(w : ℤ)) ∈ S := by
      rw [HahnSeries.coeff_sub]
      have e : ((a * b - w : ℕ) : ℤ) - ((b * a : ℕ) : ℤ) = -(w : ℤ) := by
        rw [Nat.cast_sub hwmImpl.le]; push_cast; ring
      have e' : ((a * b - w : ℕ) : ℤ) - ((a * b : ℕ) : ℤ) = -(w : ℤ) := by
        rw [Nat.cast_sub hwmImpl.le]; push_cast; ring
      have h1 := coeffCondition_27 S hy.2 hyS b (a * b - w) (Nat.sub_le _ _)
      have h2 := coeffCondition_27 S hz.2 hCoeffMemS a (a * b - w) (Nat.sub_le _ _)
      rw [e] at h1
      rw [e'] at h2
      exact S.sub_mem h1 h2
    have hrestImpl : ∑ m' ∈ L.support.erase m, L.coeff m' * (y ^ m' 0 * z ^ m' 1).coeff (-(w : ℤ)) ∈ S := by
      refine S.sum_mem fun m' hm' => ?_
      obtain ⟨hNeInProof, hm'⟩ := Finset.mem_erase.1 hm'
      set w' := m' 0 * a + m' 1 * b with hw'
      rcases lt_trichotomy w' w with hlt | heq | hgt
      · rw [(hmonImpl m').1 _ (by omega), mul_zero]
        exact S.zero_mem
      · exact absurd (hinj hm' hm heq) hNeInProof
      · have hMulEqHm : w' < a * b := hF.2 m' hm'
        refine S.mul_mem (ih _ (by omega) m' hm' rfl) ?_
        have h3 := (hmonImpl m').2.2 (w' - w) (by omega)
        have e : ((w' - w : ℕ) : ℤ) - (w' : ℤ) = -(w : ℤ) := by
          rw [Nat.cast_sub hgt.le]; ring
        rw [e] at h3
        exact h3
    have : L.coeff m = (y ^ b - z ^ a).coeff (-(w : ℤ)) -
        ∑ m' ∈ L.support.erase m, L.coeff m' * (y ^ m' 0 * z ^ m' 1).coeff (-(w : ℤ)) := by
      rw [hsum]; ring
    rw [this]
    exact S.sub_mem hlhs hrestImpl
  have hLipschitzOnWithIdentity : ∀ m, L.coeff m ∈ S := by
    intro m
    by_cases hm : m ∈ L.support
    · exact hBallMembership _ m hm rfl
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      exact S.zero_mem
  rw [hSubmoduleLeM, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow, coeff_X_pow]
  refine S.sub_mem (S.add_mem (hLipschitzOnWithIdentity m) ?_) ?_ <;> split_ifs
  all_goals first | exact S.one_mem | exact S.zero_mem

private theorem fDvdG_2 {a b : ℕ} {y z : R⸨X⸩} (hb : 0 < b) (hab : a.Coprime b)
    (hy : CoeffCondition_2 a y) (hz : CoeffCondition_2 b z) {F G : MvPolynomial (Fin 2) R} (hF : MvPolynomialAevalCondition_4 a b y z F)
    (hG : aeval ![y, z] G = 0) : F ∣ G := by
  obtain ⟨Q, H, hGLeLam, hH⟩ := gEqSupport (a := a) hb hF.2 G
  have hH0 : H = 0 := qEqZero_2 hy hz ((injOnGtAdd_2 hab).mono hH) (by
    have := congrArg (aeval ![y, z]) hGLeLam
    rw [map_add, map_mul, hF.1, zero_mul, zero_add, hG] at this
    exact this.symm)
  exact ⟨Q, by rw [hGLeLam, hH0, add_zero]⟩

private theorem injOnSupport [Nontrivial R] {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩}
    (hy : CoeffCondition_2 a y) (hz : CoeffCondition_2 b z) {L : MvPolynomial (Fin 2) R} (hL : ∀ m ∈ L.support, m 1 < a)
    (h : aeval ![y, z] (X 1 ^ a + L) = 0) : MvPolynomialAevalCondition_4 a b y z (X 1 ^ a + L) := by
  refine ⟨h, ?_⟩
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) L.support :=
    (injOnGtAdd hab).mono hL
  have hALeL : aeval ![y, z] L = -(z ^ a) := by
    rw [map_add] at h
    simp only [map_pow, aeval_X, Matrix.cons_val_one] at h
    exact eq_neg_of_add_eq_zero_right h
  have hza : CoeffCondition_2 (a * b) (z ^ a) := coeffCondition_6 hz a
  have hle : ∀ m ∈ L.support, m 0 * a + m 1 * b ≤ a * b := by
    by_contra hc
    push Not at hc
    obtain ⟨m, hm, hlt⟩ := hc
    obtain ⟨m₀, hm₀, hsup⟩ := Finset.exists_mem_eq_sup L.support ⟨m, hm⟩
      (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
    have hmax : ∀ m' ∈ L.support, m' 0 * a + m' 1 * b ≤ m₀ 0 * a + m₀ 1 * b := fun m' hm' =>
      hsup ▸ Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) hm'
    have hbig : a * b < m₀ 0 * a + m₀ 1 * b := lt_of_lt_of_le hlt (hmax m hm)
    obtain ⟨-, htop⟩ := aevalEqSupport_6 hy hz L hmax
    rw [supportEqCoeff_11 hinj hm₀, hALeL, HahnSeries.coeff_neg, hza.2 _ (by push_cast; omega), neg_zero] at htop
    exact (MvPolynomial.mem_support_iff.1 hm₀) htop.symm
  obtain ⟨-, htop⟩ := aevalEqSupport_6 (N := a * b) hy hz L hle
  rw [hALeL, HahnSeries.coeff_neg, show (-((a * b : ℕ) : ℤ)) = -((a * b : ℕ) : ℤ) from rfl, hza.1] at htop
  set submoduleInProof_8 : Fin 2 →₀ ℕ := Finsupp.single 0 b with hmb
  have hLogIdentity_46 : submoduleInProof_8 0 = b := by simp [hmb]
  have hSubmoduleIdentity_89 : submoduleInProof_8 1 = 0 := by simp [hmb]
  have hSubmoduleEqMul : submoduleInProof_8 0 * a + submoduleInProof_8 1 * b = a * b := by rw [hLogIdentity_46, hSubmoduleIdentity_89]; ring
  have hSupportEqBy_19 : submoduleInProof_8 ∈ L.support := by
    by_contra hc
    rw [Finset.sum_eq_zero] at htop
    · exact one_ne_zero (neg_eq_zero.1 htop)
    intro m' hm'
    rw [Finset.mem_filter] at hm'
    exact absurd (injOnGtAdd hab (hL m' hm'.1) (show submoduleInProof_8 1 < a by rw [hSubmoduleIdentity_89]; exact ha) (hm'.2.trans hSubmoduleEqMul.symm)
      ▸ hm'.1) hc
  have hcoefImpl : L.coeff submoduleInProof_8 = -1 := by
    rw [← hSubmoduleEqMul, supportEqCoeff_11 hinj hSupportEqBy_19] at htop
    rw [← htop]
  intro m hm
  have e : X 1 ^ a + L - X 1 ^ a + X 0 ^ b = L + X 0 ^ b := by ring
  rw [e, MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow] at hm
  by_cases hmm : submoduleInProof_8 = m
  · subst hmm
    rw [hcoefImpl] at hm
    simp [hmb] at hm
  · have hc : ¬ (Finsupp.single 0 b = m) := fun h' => hmm (hmb.trans h')
    simp only [hc, ↓reduceIte, add_zero] at hm
    have hLogLeL : m ∈ L.support := MvPolynomial.mem_support_iff.2 hm
    refine lt_of_le_of_ne (hle m hLogLeL) fun heq => hmm ?_
    exact (injOnGtAdd hab (hL m hLogLeL) (show submoduleInProof_8 1 < a by rw [hSubmoduleIdentity_89]; exact ha) (heq.trans hSubmoduleEqMul.symm)).symm

private def tagInProof {K : Type} [CommRing K] (ρ : R →+* K) : R⸨X⸩ →+* K⸨X⸩ where
  toFun x := x.map ρ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := HahnSeries.map_mul (x := x) (y := y) ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem tagEqCoeff {K : Type} [CommRing K] (ρ : R →+* K) (x : R⸨X⸩) (n : ℤ) :
    (tagInProof ρ x).coeff n = ρ (x.coeff n) := rfl

private theorem coeffConditionTag {K : Type} [CommRing K] (ρ : R →+* K) {k : ℕ} {y : R⸨X⸩} (hy : CoeffCondition_2 k y) :
    CoeffCondition_2 k (tagInProof ρ y) :=
  ⟨by rw [tagEqCoeff, hy.1, map_one], fun n hn => by rw [tagEqCoeff, hy.2 n hn, map_zero]⟩

private theorem tagEqAeval {K : Type} [CommRing K] (ρ : R →+* K) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) :
    tagInProof ρ (aeval ![y, z] F) = aeval ![tagInProof ρ y, tagInProof ρ z] (MvPolynomial.map ρ F) := by
  have h1 : (tagInProof ρ).comp (algebraMap R R⸨X⸩) = (algebraMap K K⸨X⸩).comp ρ := by
    refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, algebraMapEqHahnSeries]
    refine HahnSeries.ext (funext fun n => ?_)
    rw [tagEqCoeff]
    by_cases hn : n = 0
    · subst hn
      simp
    · simp [HahnSeries.coeff_single_of_ne hn]
  have h2 : (fun i => tagInProof ρ (![y, z] i)) = ![tagInProof ρ y, tagInProof ρ z] := by
    funext i
    fin_cases i <;> rfl
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂, h1, h2]

private theorem existsHcoefCoeff {K : Type} [CommRing K] (ρ : R →+* K) (hρ : Function.Injective ρ)
    {a b : ℕ} (hab : a.Coprime b) {y z : R⸨X⸩} (hy : CoeffCondition_2 a y) (hz : CoeffCondition_2 b z)
    {ConjData : MvPolynomial (Fin 2) K} (tagInProof_11 : MvPolynomialAevalCondition_4 a b (tagInProof ρ y) (tagInProof ρ z) ConjData) :
    ∃ F, MvPolynomialAevalCondition_4 a b y z F := by
  have hcoefImpl : ∀ m, ConjData.coeff m ∈ ρ.range := coeffMemS_3 hab (coeffConditionTag ρ hy)
    (coeffConditionTag ρ hz) ρ.range tagInProof_11 (fun w _ => ⟨_, (tagEqCoeff ρ y _).symm⟩)
    (fun w _ => ⟨_, (tagEqCoeff ρ z _).symm⟩)
  obtain ⟨F, hF⟩ : ConjData ∈ Set.range (MvPolynomial.map ρ) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact hcoefImpl m
  have hInjectiveEqBy_43 : Function.Injective (tagInProof ρ) := by
    intro x x' hxx
    ext n
    exact hρ (by rw [← tagEqCoeff, ← tagEqCoeff, hxx])
  refine ⟨F, hInjectiveEqBy_43 ?_, fun m hm => tagInProof_11.2 m ?_⟩
  · rw [tagEqAeval, hF, tagInProof_11.1, map_zero]
  · have e : MvPolynomial.map ρ (F - X 1 ^ a + X 0 ^ b) = ConjData - X 1 ^ a + X 0 ^ b := by
      simp [hF]
    rw [← e, MvPolynomial.support_map_of_injective _ hρ]
    exact hm

private theorem existsFractionRingAlgebraMap_2 (genusInProof : IsAdmissibleCoeffCondition) (extensionsInProof : SubalgebraOrderCondition) [IsDomain R] {a b : ℕ}
    (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩} (hy : CoeffCondition_2 a y) (hz : CoeffCondition_2 b z) {g : ℕ}
    (C : MvPolynomialPolynomialConstBallData R g) (hC : C.IsAdmissibleImpl) (hyCImpl : y ∈ C.ring) (hzC : z ∈ C.ring) : ∃ F, MvPolynomialAevalCondition_4 a b y z F := by
  let ρ : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hρ : Function.Injective ρ := IsFractionRing.injective R (FractionRing R)
  obtain ⟨hVal, -, -, hmem, -⟩ := (genusInProof R g C hC).2.2.2.2.2.1 (FractionRing R) ρ
  have algebraMapInProof_155 := ((extensionsInProof (FractionRing R) g (C.map ρ).ring).2 (C.map ρ) hVal rfl).2.2
  let y' : (C.map ρ).ring := ⟨tagInProof ρ y, hmem y hyCImpl⟩
  let z' : (C.map ρ).ring := ⟨tagInProof ρ z, hmem z hzC⟩
  obtain ⟨hfin, hrank⟩ := algebraMapInProof_155 a y' (coeffConditionTag ρ hy) ha
  obtain ⟨L, hL, lamInProof_78⟩ := supportEqZero_3 (C.map ρ).ring y' z' a hfin hrank
  exact existsHcoefCoeff ρ hρ hab hy hz
    (injOnSupport ha hab (coeffConditionTag ρ hy) (coeffConditionTag ρ hz) hL lamInProof_78)

theorem hFFIdentity : AvoidsCentersCondition_2 := by
  intro genusInProof extensionsInProof R _ a b y z ha hb hab hy hz
  exact ⟨fun F F' hF hF' => fIdentity_54 hab hy hz hF hF',
    fun F S hF hyS hCoeffMemS m => coeffMemS_3 hab hy hz S hF hyS hCoeffMemS m,
    fun F G hF hG => fDvdG_2 hb hab hy hz hF hG,
    fun g C hdom hC hyCImpl hzC => by
      have := hdom
      exact existsFractionRingAlgebraMap_2 genusInProof extensionsInProof ha hab hy hz C hC hyCImpl hzC⟩

end Arithmetic.MilnorWood.GenusImpl.NormalForms
