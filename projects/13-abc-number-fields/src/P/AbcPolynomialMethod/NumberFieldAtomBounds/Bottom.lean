import P.AbcPolynomialMethod.NumberFieldAtomBounds.NumberFieldLogCondition

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework NumberField modularFormCard

namespace IdealBirationalCondition

variable {F : Type} [Field F] [NumberField F]

theorem finrankFinrankPosLe_2 : 2 ≤ finrankExp_3 F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hr : 0 ≤ cfInProof F :=
    div_nonneg (Real.log_nonneg hD) (by positivity)
  have he : 1 ≤ Real.exp (cfInProof F) := Real.one_le_exp hr
  unfold finrankExp_3
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem logNonneg_3 (x : 𝓞 F) : 0 ≤ normFinrank x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

theorem normNeZero_2 {x : 𝓞 F} (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  intro h
  have h' : Algebra.norm ℚ (x : F) = 0 := by
    rw [← Algebra.coe_norm_int, h, Int.cast_zero]
  exact hx (by simpa using (Algebra.norm_eq_zero_iff (R := ℚ)).mp h')

theorem normEqInfinitePlace {x : 𝓞 F} (hx : x ≠ 0) :
    intLogHeight (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  unfold intLogHeight
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs (normNeZero_2 hx)

theorem mulEqAdd_7 {a b : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) :
    normFinrank (a * b) = normFinrank a + normFinrank b := by
  unfold normFinrank
  rw [normEqInfinitePlace (mul_ne_zero ha hb), normEqInfinitePlace ha, normEqInfinitePlace hb, ← add_div, map_mul,
      Int.cast_mul,
    abs_mul, Real.log_mul]
  · exact abs_ne_zero.mpr (by exact_mod_cast normNeZero_2 ha)
  · exact abs_ne_zero.mpr (by exact_mod_cast normNeZero_2 hb)

theorem normLeHouse_2 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem finrankFinrankPosLe (x : 𝓞 F) : normFinrank x ≤ varLocalHeight x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold normFinrank intLogHeight varLocalHeight
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((normLeHouse_2 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem houseLeB {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem logBound_21 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : varLocalHeight x ≤
    Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem logIdentity_79 {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.log (c * Real.exp t) = Real.log c + t := by
  rw [Real.log_mul hc.ne' (Real.exp_pos t).ne', Real.log_exp]

end IdealBirationalCondition

open IdealBirationalCondition in
theorem expOneLeExp (h₁ : NumberFieldExpCondition_5) (h₂ : NumberFieldHouseCondition_6) : NumberFieldHouseCondition_5 := by
  intro F _ _ u hu
  obtain ⟨v, hvImpl, hU⟩ := h₁ F u hu
  obtain ⟨V, hV, hM⟩ := h₁ F v hvImpl
  have hμ : 2 ≤ finrankExp_3 F := finrankFinrankPosLe_2
  have hcu : 1 ≤ Real.exp (normFinrank u) := Real.one_le_exp (logNonneg_3 u)
  have hcvImpl : 1 ≤ Real.exp (normFinrank v) := Real.one_le_exp (logNonneg_3 v)
  obtain ⟨hUbImpl, hMem_28, hLogEqBy_26, hArtinLSeriesIdentity_5⟩ := h₂ F (u * v) _ (by nlinarith) hU
  obtain ⟨-, hValuePos_36, -, hFlipConditionBound⟩ := h₂ F (v * V) _ (by nlinarith) hM
  have hμ0 : 0 < finrankExp_3 F := by linarith
  have hOneIdentity_14 : normFinrank v ≤ Real.log (3 * finrankExp_3 F) := by
    have := hArtinLSeriesIdentity_5
    rw [mulEqAdd_7 hu hvImpl, logIdentity_79 (by positivity)] at this
    linarith
  have hExpEqBy_62 : Real.exp (normFinrank v) ≤ 3 * finrankExp_3 F := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * finrankExp_3 F)]
    exact Real.exp_le_exp.mpr hOneIdentity_14
  have hPowEqPowSucc_5 : 3 * finrankExp_3 F * Real.exp (normFinrank v) ≤ 9 * finrankExp_3 F ^ 2 := by nlinarith
  have differentiableOnEqExp : Real.log (3 * finrankExp_3 F) ≤ Real.log (9 * finrankExp_3 F) :=
    Real.log_le_log (by positivity) (by linarith)
  refine ⟨u * v, V, v * V, by ring, mul_ne_zero hvImpl hV, hUbImpl, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [logIdentity_79 hμ0] at hLogEqBy_26
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ finrankExp_3 F)
    linarith
  ·
    have h := logBound_21 (by nlinarith) hMem_28
    rw [logIdentity_79 (by positivity)] at h
    linarith [finrankFinrankPosLe u]
  ·
    set m := max 1 (house (u : F)) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hMulEqBy_8 : ∀ w : InfinitePlace F, w (V : F) ≤ 9 * finrankExp_3 F * m := by
      intro w
      have hIccMembership := (hU w).1
      have hInlIdentity_3 := (hM w).2
      have hwu : w (u : F) ≤ m := (houseBound w _).trans (le_max_right _ _)
      have hwv : 0 ≤ w (v : F) := AbsoluteValue.nonneg _ _
      have hwV : 0 ≤ w (V : F) := AbsoluteValue.nonneg _ _
      push_cast at hIccMembership hInlIdentity_3
      rw [map_mul] at hIccMembership hInlIdentity_3
      have h1 : finrankExp_3 F ≤ m * w (v : F) := by nlinarith [mul_le_mul_of_nonneg_right hwu hwv]
      have h2 : finrankExp_3 F * w (V : F) ≤ finrankExp_3 F * (9 * finrankExp_3 F * m) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hwV]
      exact le_of_mul_le_mul_left h2 hμ0
    have h := logBound_21 (by nlinarith) (houseLeB hMulEqBy_8)
    rw [Real.log_mul (by positivity) (by positivity)] at h
    exact h.trans_eq (add_comm _ _)
  · exact logBound_21 (by nlinarith) (hValuePos_36.trans hPowEqPowSucc_5)
  · exact hFlipConditionBound.trans (Real.log_le_log (by positivity) hPowEqPowSucc_5)

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

private lemma finsuppIdentity_5 (p : ℕ) {ι ι' : Type} (n : ℕ) (f : ι → ι') (ω : ι → ℝ)
    (ω' : ι' → ℝ) (c : ℝ)
    (hω : ∀ l, ω' (f l) = c * ω l) (e : elimInr (fun _ : ι => n) → elimInr (fun _ : ι' => n))
    (he : ∀ v, (e v).1 = (f v.1.1, v.1.2)) (a : ProjectiveVarietiesCondition fun _ : ι => n) :
    asIdealEqP p ω' (a.mapDomain e) = c * asIdealEqP p ω a := by
  unfold asIdealEqP
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_smul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [natDegreeBound, he, hω, nsmul_eq_mul]
  ring

private lemma bEqMapDomain {σ τ K : Type} [CommRing K] (e : σ → τ) (G : MvPolynomial σ K)
    {d : τ →₀ ℕ} (hd : d ∈ (rename e G).support) : ∃ a ∈ G.support, a.mapDomain e = d := by
  obtain ⟨a, ha, hG⟩ := coeff_rename_ne_zero e G d (mem_support_iff.1 hd)
  exact ⟨a, mem_support_iff.2 hG, ha⟩

theorem memRestrictSupportIffFinsupp : PrimeSubmoduleDepCondition_2 := by
  intro p _ K _ ι ι' n f ω ω' c γ hc hω
  constructor
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := bEqMapDomain _ G hd
    have h : asIdealEqP p ω a ≤ γ := (mem_restrictSupport_iff K).1 hG ha
    refine (finsuppIdentity_5 p n f ω ω' c hω _ ?_ a).trans_le (mul_le_mul_of_nonneg_left h hc)
    exact fun _ => rfl
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := bEqMapDomain _ G hd
    have h : γ ≤ asIdealEqP p ω a := (mem_restrictSupport_iff K).1 hG ha
    refine (mul_le_mul_of_nonneg_left h hc).trans_eq (finsuppIdentity_5 p n f ω ω' c hω _ ?_ a).symm
    exact fun _ => rfl

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace RenameXCoeffMkTheory

theorem aevalIdentityIdentity_73 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ)
    (f : ι → ι')
    (l : ι) :
    renameElimInr K n f ((aevalIdentity p (fun _ : ι => n) K l).coeff 0) =
        (aevalIdentity p (fun _ : ι' => n) K (f l)).coeff 0 := by
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs with h
  · exact rename_X _ _
  · exact map_zero _

end RenameXCoeffMkTheory

theorem grpOverAevalX : PrimeGrpOverCondition := by
  intro p _ K _ ι ι' n f l
  rw [grpOver, grpOver, aeval_X, aeval_X, map_pow, RenameXCoeffMkTheory.aevalIdentityIdentity_73]

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

end

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace RenameCRenameXTheory

theorem wittVectorEqAevalIdentity_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (l : ι) :
    WittVector.map (renameElimInr K n f).toRingHom (aevalIdentity p (fun _ : ι => n) K l) =
        aevalIdentity p (fun _ : ι' => n) K (f l) := by
  refine WittVector.ext fun j => ?_
  simp only [WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk]
  split_ifs with h
  · simp only [renameElimInr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X _ _
  · simp

theorem wittVectorIdentity_12 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (a : WittVector p K) :
    WittVector.map (renameElimInr K n f).toRingHom (WittVector.map (C : K →+* idealMvPowerSeries K fun _ : ι => n) a) =
      WittVector.map (C : K →+* idealMvPowerSeries K fun _ : ι' => n) a := by
  refine WittVector.ext fun j => ?_
  simp [WittVector.map_coeff, renameElimInr]

end RenameCRenameXTheory

theorem mvPolynomialInductionOn_2 : PrimeMvPolynomialCondition_11 := by
  intro p _ ι ι' n f P
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, eval₂_C, RenameCRenameXTheory.wittVectorIdentity_12]
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P l hP => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hP, RenameCRenameXTheory.wittVectorEqAevalIdentity_2]

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeWittVectorCondition_16

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι ι' κ κ' : Type} {n : ℕ}

theorem subfieldIdentity {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (ψ : S →ₐ[K] S')
    (r : Pt p κ S) (G : idealMvPowerSeries K fun _ : κ => n) :
    ψ (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ => n)
        (fun i => WittVector.map ψ.toRingHom (r i)) G := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

theorem subfieldIdentityWittVectorGt (h₂ : PrimeCondition_12) (f : ι → ι') (e : κ → κ') (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n))
    (r' : Pt p κ' (idealMvPowerSeries K fun _ : ι' => n))
    (hr : ∀ i, r' (e i) = WittVector.map (renameElimInr K n f).toRingHom (r i))
    (G : idealMvPowerSeries K fun _ : κ => n) :
    renameElimInr K n f (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ' => n) r' (renameElimInr K n e G) := by
  rw [h₂ p K (idealMvPowerSeries K fun _ : ι' => n) κ κ' n e r' G, subfieldIdentity]
  have hreImpl : (fun i => r' (e i)) = fun i => WittVector.map (renameElimInr K n f).toRingHom (r i) := funext hr
  rw [hreImpl]

end PrimeWittVectorCondition_16

open PrimeWittVectorCondition_16 in
theorem zeroLeOneOneMul (h₁ : PrimeSubmoduleDepCondition_2) (h₂ : PrimeCondition_12) : PrimeWittVectorCondition_16 := by
  intro p _ K _ ι ι' κ κ' n k k' f e r r' hk hr
  rintro _ ⟨x, ⟨G, hG, rfl⟩, rfl⟩
  obtain ⟨logSc, hLe⟩ := hG
  refine ⟨renameElimInr K n e G, ⟨?_, ?_⟩, (subfieldIdentityWittVectorGt h₂ f e r r' hr G).symm⟩
  · have h := (h₁ p K κ κ' n e 1 1 1 1 zero_le_one fun _ => (one_mul _).symm).2 ⟨G, logSc, rfl⟩
    rwa [one_mul] at h
  · have h := (h₁ p K κ κ' n e 1 1 1 k zero_le_one fun _ => (one_mul _).symm).1 ⟨G, hLe, rfl⟩
    rw [one_mul] at h
    have hmono : submoduleDep p (fun _ : κ' => n) K 1 (k : ℝ) ≤ submoduleDep p (fun _ : κ' => n) K 1 (k' : ℝ) := by
      unfold submoduleDep
      exact restrictSupport_mono K fun a (ha : asIdealEqP p 1 a ≤ (k : ℝ)) =>
          ha.trans (by exact_mod_cast hk)
    exact hmono h

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeSubfieldCondition_18

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem mulIdentity_641 {v : elimInr dep} {k : ℕ} {a : ProjectiveVarietiesCondition dep} (ha : a ∈ ((X v ^ k : idealMvPowerSeries K dep)).support) :
    asIdealEqP p 1 a = k * natDegreeBound p v := by
  classical
  rw [X_pow_eq_monomial] at ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem depBound {γ γ' : ℝ} (h : γ ≤ γ') {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K 1 γ) :
    Q ∈ submoduleDep p dep K 1 γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

def bottomImpl {n : ℕ} (hn : 0 < n) (l : ι) : elimInr fun _ : ι => n := ⟨(l, 0), hn⟩

theorem bottomEqOne {n : ℕ} (hn : 0 < n) (l : ι) :
    ((p ^ (n - 1) : ℕ) : ℝ) * natDegreeBound p (bottomImpl hn l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  simp only [natDegreeBound, bottomImpl, Nat.cast_pow, hpn, zero_add, pow_one]
  field_simp

theorem tIdentity_17 {n : ℕ} (hn : 0 < n) (l : ι) (t : ℕ) {a : ProjectiveVarietiesCondition fun _ : ι => n}
    (ha : a ∈ ((X (bottomImpl hn l) ^ (p ^ (n - 1) * t) : idealMvPowerSeries K fun _ : ι => n)).support) :
        asIdealEqP p 1 a = t := by
  rw [mulIdentity_641 ha, Nat.cast_mul, mul_comm ((p ^ (n - 1) : ℕ) : ℝ), mul_assoc, bottomEqOne, mul_one]

theorem bottomMemSubmoduleDep {n : ℕ} (hn : 0 < n) (l : ι) :
    (X (bottomImpl hn l) ^ p ^ (n - 1) : idealMvPowerSeries K fun _ : ι => n) ∈ submoduleDep p (fun _ : ι => n) K 1 1 := by
  refine depIffSupport.2 fun a ha => ?_
  rw [← mul_one (p ^ (n - 1))] at ha
  rw [tIdentity_17 hn l 1 ha, Nat.cast_one]
end degrees

variable {p : ℕ} [Fact p.Prime] {ν κ : Type} {n : ℕ}

theorem depIdentity_4 (hn : 0 < n) (l : ν) :
    grpOver p (fun _ : ν => n) (ResidueGeometry.PrimeFieldClosure p) (X l) = X (bottomImpl hn l) ^ p ^ (n - 1) := by
  simp [grpOver, aevalIdentity, bottomImpl, hn]

theorem evalEqCoeff_8 (hn : 0 < n) (m : WittVectorSubfieldCarrier p) (a b c : ν) :
    (eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ν => n) (ResidueGeometry.PrimeFieldClosure p))
        (C m * X a - X b * X c)).coeff 0 =
      C (m.coeff 0) * X (bottomImpl hn a) - X (bottomImpl hn b) * X (bottomImpl hn c) := by
  change WittVector.constantCoeff _ = _
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, map_sub, map_mul]
  simp [WittVector.map_coeff, aevalIdentity, bottomImpl, hn]

theorem subfieldMemSubmoduleDep {γ : ℝ} (N : ℕ) {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ν => n}
    (hQ : Q ∈ submoduleDep p (fun _ : ν => n) (ResidueGeometry.PrimeFieldClosure p) 1 γ) :
    (N : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ν => n) * Q ∈ submoduleDep p (fun _ : ν => n) (ResidueGeometry.PrimeFieldClosure p) 1 γ := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem hQ N

theorem coeffMemSubfield (hn : 0 < n) (r : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ν => n)) (i : κ)
    {t k' : ℕ}
    (ht : 1 ≤ t) (mulIdentity_19 : t ≤ k') : ((r i).coeff 0 ^ p ^ (n - 1)) ^ t ∈ submoduleInProof_15 p
        (ResidueGeometry.PrimeFieldClosure p) n k' r := by
  rw [← pow_mul, submoduleInProof_15]
  refine ⟨X (bottomImpl hn i) ^ (p ^ (n - 1) * t),
      ⟨depIffSupport_3.2 fun a ha => ?_, depIffSupport.2 fun a ha => ?_⟩, ?_⟩
  · rw [tIdentity_17 hn i t ha]; exact_mod_cast ht
  · rw [tIdentity_17 hn i t ha]; exact_mod_cast mulIdentity_19
  · change ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) r (X (bottomImpl hn i) ^ _) = _
    rw [map_pow, ev, aeval_X]
    rfl

end PrimeSubfieldCondition_18

open PrimeSubfieldCondition_18 in
theorem depIdentityCoeff : PrimeSubfieldCondition_18 := by
  intro p _ ν κ n k k' g r i m a b c hn hm hgk hk hr
  rw [depIdentity_4 hn a, depIdentity_4 hn b]
  have hR : (r i).coeff 0 = C (m.coeff 0) * X (bottomImpl hn a) - X (bottomImpl hn b) * X
      (bottomImpl hn c) := by
    rw [hr, evalEqCoeff_8 hn]
  have hm0 : m.coeff 0 ≠ 0 := (hm.map WittVector.constantCoeff).ne_zero
  have hc0 : m.coeff 0 ^ p ^ (n - 1) ≠ 0 := pow_ne_zero _ hm0
  have isIntegralInProof_184 : (r i).coeff 0 ^ p ^ (n - 1) =
      C (m.coeff 0 ^ p ^ (n - 1)) * X (bottomImpl hn a) ^ p ^ (n - 1) -
      X (bottomImpl hn b) ^ p ^ (n - 1) * X (bottomImpl hn c) ^ p ^ (n - 1) := by
    rw [hR, sub_pow_char_pow, mul_pow, mul_pow, map_pow]
  have hA : X (bottomImpl hn a) ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1))⁻¹ *
      ((r i).coeff 0 ^ p ^ (n - 1) + X (bottomImpl hn b) ^ p ^ (n - 1) * X
          (bottomImpl hn c) ^ p ^ (n - 1)) := by
    rw [isIntegralInProof_184, sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ s ?_
  rw [hA, mul_pow, ← map_pow, mul_assoc, ← smul_eq_C_mul, add_pow, Finset.sum_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht => ?_)
  have eqnCutSubIff : t ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have hb := bottomMemSubmoduleDep (p := p) (K := ResidueGeometry.PrimeFieldClosure p) hn b
  have hc := bottomMemSubmoduleDep (p := p) (K := ResidueGeometry.PrimeFieldClosure p) hn c
  rcases Nat.eq_zero_or_pos t with rfl | ht0Impl
  · rw [pow_zero, one_mul, Nat.sub_zero, mul_pow, show ∀ u v w z :
        idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
    refine depBound ?_ (mulMemDep (subfieldMemSubmoduleDep _ (powMemDep hc g)) hy)
    have : g + k ≤ k' := by omega
    have : ((g + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast at this
    linarith
  · rw [show ∀ u v w z : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right
        (coeffMemSubfield hn r i ht0Impl (k' := k') (by omega))) ?_
    refine depBound ?_ (mulMemDep (subfieldMemSubmoduleDep _ (powMemDep (mulMemDep hb hc) (g - t))) hy)
    have : (g - t) * 2 + k ≤ k' := by omega
    have : (((g - t) * 2 + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast [Nat.cast_sub eqnCutSubIff] at this ⊢
    linarith
end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

end
