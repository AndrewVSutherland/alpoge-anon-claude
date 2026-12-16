import P.ArithmeticHyperbolicity.StalksLocalRings.DerivationCarrier
import P.ArithmeticHyperbolicity.StalksLocalRings.DerivationCarrier2

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : Model k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

def derivationCarrier_2 (D : ModelMvPolynomialDualIsHomogeneous Y₀ Y g d b₀) (b : Fin (Y.M + 1)) (i : Fin D.R) : DerivationCarrier k K :=
  (Y.x b ^ (D.e - 1))⁻¹ • D.ν i

def dualInProof_74 (D : ModelMvPolynomialDualIsHomogeneous Y₀ Y g d b₀) (b : Fin (Y.M + 1)) (a : Fin D.P) :
    Module.Dual K (DerivationCarrier k K) :=
  (Y.x b ^ (D.kf + 1))⁻¹ • D.ω a

variable (D : ModelMvPolynomialDualIsHomogeneous Y₀ Y g d b₀) (b : Fin (Y.M + 1))

theorem submoduleChartMembership_2 (i : Fin D.R) : derivationCarrier_2 D b i ∈ submoduleChart_4 Y₀ Y g d b₀ b := by
  rw [D.hSubmoduleChartIdentity_2 b]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem dualMemFormsOn (a : Fin D.P) : dualInProof_74 D b a ∈ formsOnImpl Y₀ Y g d b₀ b := by
  rw [D.hFormsOnIdentity b]
  exact Submodule.subset_span ⟨a, rfl⟩

theorem powIdentity_463 (i : Fin D.R) : D.ν i = Y.x b ^ (D.e - 1) • derivationCarrier_2 D b i :=
  (smul_inv_smul₀ (pow_ne_zero _ (Y.x_ne b)) _).symm

theorem dualIdentity_9 (a : Fin D.P) : D.ω a = Y.x b ^ (D.kf + 1) • dualInProof_74 D b a :=
  (smul_inv_smul₀ (pow_ne_zero _ (Y.x_ne b)) _).symm

theorem submoduleChartEqSubmodule_2 :
    submoduleChart_4 Y₀ Y g d b₀ b = Submodule.span (Y.chartImpl b) (Set.range (derivationCarrier_2 D b)) :=
  D.hSubmoduleChartIdentity_2 b

theorem formsOnEqSubmodule_2 :
    formsOnImpl Y₀ Y g d b₀ b = Submodule.span (Y.chartImpl b) (Set.range (dualInProof_74 D b)) :=
  D.hFormsOnIdentity b

variable {q : PrimeSpectrum (Y.chartImpl b)} {v : Module.Basis (Fin (n + 1)) K (DerivationCarrier k K)}

theorem aevalEqRepr_2 (i : Fin D.R) (l : Fin (Y.M + 1)) :
    aeval Y.x (D.σ i l) / Y.x b ^ D.e =
      ∑ m, v.repr (derivationCarrier_2 D b i) m * (arithmeticHyperbolic_3 (v m) (Y.x l) / Y.x b) := by
  have hxb := Y.x_ne b
  have h2 : derivationCarrier_3 (Y.x l) (derivationCarrier_2 D b i) =
      ∑ m, v.repr (derivationCarrier_2 D b i) m * arithmeticHyperbolic_3 (v m) (Y.x l) := by
    conv_lhs => rw [← v.sum_repr (derivationCarrier_2 D b i)]
    simp only [map_sum, map_smul, derivationCarrierIdentity, smul_eq_mul]
  have he : Y.x b ^ D.e = Y.x b ^ (D.e - 1) * Y.x b := by
    rw [← pow_succ, Nat.sub_add_cancel D.oneBound_16]
  rw [D.hAevalIdentity, ← derivationCarrierIdentity, powIdentity_463 D b i, map_smul, h2, he, smul_eq_mul,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp

theorem aevalEqRepr (i : Fin D.R) (a : Fin D.P) :
    aeval Y.x (D.θ i a) / Y.x b ^ (D.e + D.kf) =
      ∑ m, v.repr (derivationCarrier_2 D b i) m * dualInProof_74 D b a (v m) := by
  have hxb := Y.x_ne b
  have h2 : dualInProof_74 D b a (derivationCarrier_2 D b i) =
      ∑ m, v.repr (derivationCarrier_2 D b i) m * dualInProof_74 D b a (v m) := by
    conv_lhs => rw [← v.sum_repr (derivationCarrier_2 D b i)]
    simp only [map_sum, map_smul, smul_eq_mul]
  have he : Y.x b ^ (D.e + D.kf) = Y.x b ^ (D.kf + 1) * Y.x b ^ (D.e - 1) := by
    rw [← pow_add]
    congr 1
    have := D.oneBound_16
    omega
  rw [D.hAevalIdentity_2, dualIdentity_9 D b a, powIdentity_463 D b i, LinearMap.smul_apply, map_smul, h2, he,
    smul_eq_mul, smul_eq_mul]
  field_simp

variable {z : Fin n → K} {a : Fin n → ℕ} {TrdegOverCondition : Fin n → Derivation k K K}

theorem aevalEqDual (hvImpl : ⇑v = derivationCarrier (smoothTransitionLog z a) TrdegOverCondition (Y.x b)) (c : Fin D.P) :
    aeval Y.x (D.u c) / Y.x b ^ (D.kf + 1) = dualInProof_74 D b c (v 0) := by
  have hxb := Y.x_ne b
  rw [D.mulEqOne_37, dualIdentity_9 D b c, hvImpl]
  simp only [derivationCarrier, Fin.cons_zero, LinearMap.smul_apply, smul_eq_mul]
  field_simp

theorem derivationCarrierEq (hvImpl : ⇑v = derivationCarrier (smoothTransitionLog z a) TrdegOverCondition (Y.x b)) (l : Fin (Y.M + 1)) :
    arithmeticHyperbolic_3 (v 0) (Y.x l) / Y.x b = Y.x l / Y.x b := by
  rw [hvImpl]
  simp [derivationCarrier, arithmeticHyperbolic_3]

theorem succEqMul (hvImpl : ⇑v = derivationCarrier (smoothTransitionLog z a) TrdegOverCondition (Y.x b)) (m : Fin n)
    (l : Fin (Y.M + 1)) :
    arithmeticHyperbolic_3 (v m.succ) (Y.x l) / Y.x b = smoothTransitionLog z a m * TrdegOverCondition m (Y.x l / Y.x b) := by
  have hxb := Y.x_ne b
  rw [hvImpl, Derivation.leibniz_div]
  simp only [derivationCarrier, Fin.cons_succ, arithmeticHyperbolic_3, Derivation.smul_apply, smul_eq_mul]
  field_simp
  ring

section Regular

variable (ht : ∀ m, ∃ t : Y.chartImpl b, t ∉ q.asIdeal ∧ (t : K) • v m ∈ submoduleChart_4 Y₀ Y g d b₀ b)
  (hreg : ∀ w ∈ submoduleChart_4 Y₀ Y g d b₀ b, ∀ m, v.repr w m ∈ Y.localRingImpl b q)

include hreg in
theorem reprMemLocalRing (i : Fin D.R) (m : Fin (n + 1)) :
    v.repr (derivationCarrier_2 D b i) m ∈ Y.localRingImpl b q :=
  hreg _ (submoduleChartMembership_2 D b i) m

include ht in
theorem dualMemLocalRing (c : Fin D.P) (m : Fin (n + 1)) :
    dualInProof_74 D b c (v m) ∈ Y.localRingImpl b q := by
  obtain ⟨t, cardLeOfAddLeRight, htv⟩ := ht m
  refine ⟨t, cardLeOfAddLeRight, ?_⟩
  have := submoduleChartIffChart.mp (dualMemFormsOn D b c) _ htv
  simpa only [map_smul, smul_eq_mul] using this

include ht in
theorem localRingMembership_5 (m : Fin (n + 1)) (l : Fin (Y.M + 1)) :
    arithmeticHyperbolic_3 (v m) (Y.x l) / Y.x b ∈ Y.localRingImpl b q := by
  obtain ⟨t, cardLeOfAddLeRight, htv⟩ := ht m
  refine ⟨t, cardLeOfAddLeRight, ?_⟩
  have := chartMembership_4 htv l
  rw [← derivationCarrierIdentity, map_smul, smul_eq_mul, derivationCarrierIdentity, mul_div_assoc] at this
  exact this

include ht in
theorem chartIdentity_2 (m : Fin (n + 1)) : ∃ t : Y.chartImpl b, t ∉ q.asIdeal ∧
    ∃ r : Fin D.R → Y.chartImpl b, ∀ m', ∑ i, (r i : K) * v.repr (derivationCarrier_2 D b i) m' =
      if m = m' then (t : K) else 0 := by
  obtain ⟨t, cardLeOfAddLeRight, htv⟩ := ht m
  rw [submoduleChartEqSubmodule_2 D b] at htv
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.chartImpl b)).mp htv
  refine ⟨t, cardLeOfAddLeRight, r, fun m' => ?_⟩
  have := congrArg (fun w => v.repr w m') hr
  simp only [map_sum, Subalgebra.smul_def, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at this
  rw [this, mul_ite, mul_one, mul_zero]

include hreg in
theorem chartIdentity_5 : ∃ t : Y.chartImpl b, t ∉ q.asIdeal ∧ ∀ m, ∃ r : Fin D.P → Y.chartImpl b,
    ∀ m', ∑ c, (r c : K) * dualInProof_74 D b c (v m') = if m' = m then (t : K) else 0 := by
  classical
  have hP := fun i m => reprMemLocalRing D b hreg i m
  choose s hsq hsP using hP
  let t : Y.chartImpl b := ∏ i, ∏ m, s i m
  have cardLeOfAddLeRight : t ∉ q.asIdeal := by
    intro h
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    obtain ⟨m, -, hm⟩ := Ideal.IsPrime.prod_mem_iff.mp hi
    exact hsq i m hm
  have htP : ∀ i m, (t : K) * v.repr (derivationCarrier_2 D b i) m ∈ Y.chartImpl b := by
    intro i m
    obtain ⟨c, hc⟩ : s i m ∣ t :=
      (Finset.dvd_prod_of_mem (fun m => s i m) (Finset.mem_univ m)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ m, s i m) (Finset.mem_univ i))
    rw [hc, Subalgebra.coe_mul, mul_comm (s i m : K), mul_assoc]
    exact mul_mem c.2 (hsP i m)
  refine ⟨t, cardLeOfAddLeRight, fun m => ?_⟩
  have hform : (t : K) • v.coord m ∈ formsOnImpl Y₀ Y g d b₀ b := by
    rw [submoduleChartIffChart]
    intro w hw
    rw [submoduleChartEqSubmodule_2 D b] at hw
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.chartImpl b)).mp hw
    simp only [LinearMap.smul_apply, map_sum, Subalgebra.smul_def, map_smul,
      Module.Basis.coord_apply, smul_eq_mul]
    exact sum_mem fun i _ => mul_mem (r i).2 (htP i m)
  rw [formsOnEqSubmodule_2 D b] at hform
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.chartImpl b)).mp hform
  refine ⟨r, fun m' => ?_⟩
  have := congrArg (fun f : Module.Dual K (DerivationCarrier k K) => f (v m')) hr
  simp only [LinearMap.sum_apply, Subalgebra.smul_def, LinearMap.smul_apply,
    smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at this
  rw [this, mul_ite, mul_one, mul_zero]

end Regular

end Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory
