module
public import P.AbcRelativeForms.TaylorHenselLifting.WittVector

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.WittTaylorExpansion Arithmetic.V.GrowthSteps.WittVectorCondition
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

private theorem derivationMemSubmoduleDep {p : ℕ} [Fact p.Prime] {γ : Type} {s n : ℕ} (hn : 0 < n) (c₀ : γ → PrimeFieldClosure p)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    derivationInProof_2 (fun g => (C (c₀ g) : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n)) (fun l => X ⟨(l, 0), hn⟩) f ∈
      submoduleDep p _ (PrimeFieldClosure p) 1 (f.totalDegree * ((p : ℝ) / p ^ n)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  refine evalMemTotalDegree
    (fun e : ℕ => {Q | Q ∈ submoduleDep p (fun _ : Fin s => n) (PrimeFieldClosure p) 1 (e * ((p : ℝ) / p ^ n))})
    (fun a b hab Q hQ => depIffSupport.2 fun d hd => (depIffSupport.1 hQ d hd).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hq)) (fun m => ?_)
    (fun e Q Q' hQ hQ' =>
      Submodule.add_mem (submoduleDep p (fun _ : Fin s => n) (PrimeFieldClosure p) 1 (e * ((p : ℝ) / p ^ n))) hQ hQ')
    (fun e e' Q Q' hQ hQ' => ?_) _ (fun i => ?_) f
  · change (m : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n) ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (((0 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rw [Nat.cast_zero, zero_mul, ← map_intCast (C : PrimeFieldClosure p →+* idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n) m]
    exact depMembership_5 _ le_rfl
  · have h := mulMemDep hQ hQ'
    change Q * Q' ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (((e + e' : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rwa [Nat.cast_add, add_mul]
  · cases i with
    | inl g => exact depMembership_5 _ (by positivity)
    | inr l =>
      change (X ⟨(l, 0), hn⟩ : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n) ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (((1 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
      have h := UniformlyEncardCondition.depMembership_6 p (PrimeFieldClosure p) n (η := Fin s) ⟨(l, 0), hn⟩
      simpa [natDegreeBound] using h

private theorem powBoundInProof_120 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : (b + 1) ^ 5 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticInProof
  calc (b + 1) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 5 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))

private theorem bLePow {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)

private theorem addBound_234 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatrixTranslateIsSymmPhaseCases a G G') (g c₁ c₂ : ℕ)
    (h₁ : c₁ ≤ G (g + (2 * g + 1))) (h₂ : c₂ ≤ G (1 + g)) :
    (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G' g := by
  have hf := powBoundInProof_120 hS.1
  have hmono := hS.1.1
  have hidImpl : ∀ b, b ≤ G b := by
    intro b
    have depInProof_131 : (b + 1) ^ 1 ≤ (b + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num)
    have := hf b
    rw [pow_one] at depInProof_131
    omega
  set X := G (g + (2 * g + 1)) with hX
  have hSubmoduleSubfieldIdentity_2 : g ≤ X := le_trans (by omega) (hidImpl (g + (2 * g + 1)))
  have hZModEqLinearCombination : c₂ ≤ X := h₂.trans (hmono (by omega))
  have aevalEqEvalEval : (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ (X + 1) ^ 5 := by
    have e : (X + 1) ^ 3 = (X + (X + X * X)) * X + (X * X + 3 * X + 1) := by ring
    calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g))
        ≤ (X + 1) * ((X + 1) * ((X + (X + X * X)) * X)) := by gcongr
      _ ≤ (X + 1) * ((X + 1) * (X + 1) ^ 3) := by rw [e]; gcongr; exact Nat.le_add_right _ _
      _ = (X + 1) ^ 5 := by ring
  have h3 : g + (2 * g + 1) ≤ G g := by
    have memComplSingletonIff_5 : (g + 1) ^ 2 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
    have : g + (2 * g + 1) ≤ (g + 1) ^ 2 := by
      have e : (g + 1) ^ 2 = g * g + 2 * g + 1 := by ring
      have := Nat.le_mul_self g
      omega
    exact this.trans (memComplSingletonIff_5.trans (hf g))
  calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G X := aevalEqEvalEval.trans (hf X)
    _ ≤ G (G (G g)) := hmono (hmono h3)
    _ = G^[3] g := rfl
    _ ≤ G^[6] (G^[3] g) := bLePow hidImpl 6 _
    _ = G^[9] g := (Function.iterate_add_apply G 6 3 g).symm
    _ ≤ G' g := hS.2 g

theorem cardUnit : WittVectorCondition := by
  intro a G G' hS hR γ Φ _ _ s 𝓜 I n g hV hn hna
  obtain ⟨hM, hAnalyticAtLeMax, hB⟩ := hV
  have hg1 : 1 ≤ g := by
    have := hB.1
    simp only [Fintype.card_unit] at this
    omega
  have hHTy_2 := hB.2.1
  have hBMemW := hB.2.2.1
  have hHTy := hB.2.2.2.1
  obtain ⟨c₁, hc₁, hR₁⟩ := hR g (2 * g + 1) n hna
  obtain ⟨c₂, hc₂, hR₂⟩ := hR 1 g n hna
  have hbound := addBound_234 hS g c₁ c₂ hc₁ hc₂
  refine ⟨(c₂ + (g + g * c₁)) * g, le_trans ?_ hbound, fun p _ c hc P hP => ?_⟩
  · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))
  classical
  obtain ⟨a₀, subringInProof_504, b₀, e₀, hAnalyticAtUniv⟩ := hAnalyticAtLeMax
  by_cases hU : Nontrivial (AdjoinRootCarrier 𝓜 c)
  swap
  · refine ⟨0, fun _ => Submodule.zero_mem _, fun S _ _ T Θ v hptImpl => ?_⟩
    rcases subsingleton_or_nontrivial S with hS' | hS'
    · exact Subsingleton.elim _ _
    obtain ⟨φ, -, -⟩ := hwEqZero 𝓜 c hptImpl
    exact absurd φ.domain_nontrivial hU
  obtain ⟨wittVector_122, elimInr_9, hFrameIdentity_4, hElimInr⟩ := wittVectorEqAdjoinRoot 𝓜 c hM hc
  set hEvalIdentity_19 := wittVector_32 𝓜 c with hTU
  set cUImpl := wittVector_31 𝓜 c with hcU
  set realInProof_3 := AdjoinRoot.root (polynomialLocalization 𝓜 c) with hθ₀
  set D := derivationInProof_2 cUImpl hEvalIdentity_19 𝓜.dl with denInProof_12
  have hD : IsUnit D := hElimInr.1
  have hD0 : IsUnit (D.coeff 0) := by
    simpa [WittVector.constantCoeff_apply] using hD.map (WittVector.constantCoeff (p := p) (R := AdjoinRootCarrier 𝓜 c))
  set u : AdjoinRootCarrier 𝓜 c := ↑hD0.unit⁻¹ with hudef
  have hCoeffEqMulValInv : D.coeff 0 * u = 1 := hD0.mul_val_inv
  set x : Option (Fin s) → WittVector p (AdjoinRootCarrier 𝓜 c) := fun o => o.elim (WittVector.teichmuller p realInProof_3) hEvalIdentity_19 with hx
  set y : Option (Option (Fin s)) → WittVector p (AdjoinRootCarrier 𝓜 c) := fun o => o.elim (WittVector.teichmuller p u) x with hy
  obtain ⟨-, -, -, -, hint, hWittVector_18, hHmono_16, hsub⟩ := UniformlyEncardCondition.monotoneWittVector p (PrimeFieldClosure p) n _ (AdjoinRootCarrier 𝓜 c) y
  have hTy' : ∀ l, UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y 1 (hEvalIdentity_19 l) := fun l =>
    UniformlyEncardCondition.oneMulDepMembership p (PrimeFieldClosure p) n y (some (some l))
  have hSubfieldIdentity_18 : UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y 1 (WittVector.teichmuller p realInProof_3) :=
    UniformlyEncardCondition.oneMulDepMembership p (PrimeFieldClosure p) n y (some none)
  have hSubfieldIdentity_14 : UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y 1 (WittVector.teichmuller p u) :=
    UniformlyEncardCondition.oneMulDepMembership p (PrimeFieldClosure p) n y none
  have hAevalEqAlgebraMap_6 : UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p realInProof_3) := by
    rw [Nat.cast_one]; exact hSubfieldIdentity_18
  have huy : UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p u) := by
    rw [Nat.cast_one]; exact hSubfieldIdentity_14
  have hcyImpl : ∀ i, UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y 1 (cUImpl i) := fun i => by
    have h := wittVectorAlgebraMap (n := n) y (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have hEvalGtInl : ∀ l, UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n x 1 (hEvalIdentity_19 l) := fun l =>
    UniformlyEncardCondition.oneMulDepMembership p (PrimeFieldClosure p) n x (some l)
  have hcx : ∀ i, UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n x 1 (cUImpl i) := fun i => by
    have h := wittVectorAlgebraMap (n := n) x (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have hSubfieldIdentity_6 : ∀ m : ℤ, UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y g (m : WittVector p (AdjoinRootCarrier 𝓜 c)) := fun m =>
    gcongrInProof (c := 0) (by simpa using hint m) (Nat.zero_le g)
  set addCasesSym := 𝓜.W.map (derivationInProof_2 cUImpl hEvalIdentity_19) with maximalIdealValuation_2
  have hNatDegreeIdentity : addCasesSym.natDegree ≤ g := Polynomial.natDegree_map_le.trans hBMemW.1
  have hSubfieldIdentity_16 : ∀ k, UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y ((2 * g + 1 : ℕ) : ℝ) (addCasesSym.coeff k) := fun k => by
    rw [maximalIdealValuation_2, Polynomial.coeff_map]
    exact gcongrInProof (derivationInProof_19 y cUImpl hEvalIdentity_19 hcyImpl hTy' _ (hBMemW.2 k).1) (by omega)
  have hEvalEqPolynomial_2 : addCasesSym.eval wittVector_122 = 0 := by rw [maximalIdealValuation_2, Polynomial.eval_map]; exact hElimInr.2.1
  have hsatImpl : AevalCondition_2 I cUImpl := mvPolynomialAeval_2 (WittVector.map (algebraMap (PrimeFieldClosure p) (AdjoinRootCarrier 𝓜 c))) hc
  obtain ⟨-, -, hMatrixMembership⟩ := hAnalyticAtUniv (WittVector p (AdjoinRootCarrier 𝓜 c)) cUImpl hEvalIdentity_19 wittVector_122 elimInr_9 hsatImpl hElimInr.1 hElimInr.2.1 hElimInr.2.2
  have hElimInrIdentity : (elimInr_9 e₀).coeff 0 * ((Polynomial.derivative addCasesSym).eval wittVector_122).coeff 0 = 1 := by
    rw [maximalIdealValuation_2, Polynomial.derivative_map, Polynomial.eval_map, ← WittVector.mul_coeff_zero]
    change (elimInr_9 e₀ * evalDerivation cUImpl hEvalIdentity_19 wittVector_122 (Polynomial.derivative 𝓜.W)).coeff 0 = 1
    rw [hMatrixMembership, WittVector.one_coeff_zero]
  have hlev : ∀ a' : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ),
      (evalDerivation cUImpl hEvalIdentity_19 wittVector_122 a').coeff 0 = (evalDerivation cUImpl hEvalIdentity_19 (WittVector.teichmuller p realInProof_3) a').coeff 0 := by
    intro a'
    have e1 := elimIdentity WittVector.constantCoeff cUImpl hEvalIdentity_19 wittVector_122 a'
    have e2 := elimIdentity WittVector.constantCoeff cUImpl hEvalIdentity_19 (WittVector.teichmuller p realInProof_3) a'
    simp only [WittVector.constantCoeff_apply] at e1 e2
    rw [e1, e2, hFrameIdentity_4, WittVector.teichmuller_coeff_zero]
  have hElimInrIdentity_2 : (elimInr_9 e₀).coeff 0 =
      u * (evalDerivation cUImpl hEvalIdentity_19 (WittVector.teichmuller p realInProof_3) (𝓜.el e₀)).coeff 0 := by
    rw [← hlev, ← hElimInr.2.2 e₀, WittVector.mul_coeff_zero, ← mul_assoc, mul_comm u, hCoeffEqMulValInv, one_mul]
  have hWittVectorIdentity_3 : UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y ((2 * g + 1 : ℕ) : ℝ)
      (WittVector.teichmuller p ((elimInr_9 e₀).coeff 0)) := by
    rw [hElimInrIdentity_2, map_mul]
    have hz := wittVectorTeichmuller_2 (castOnePowZero y cUImpl hEvalIdentity_19 hcyImpl hTy' (𝓜.el e₀) (hHTy e₀) hAevalEqAlgebraMap_6)
    exact gcongrInProof (hHmono_16 _ _ _ _ huy hz) (by omega)
  have hSubfieldIdentity_9 : UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y c₁ wittVector_122 :=
    hR₁ p (PrimeFieldClosure p) _ (AdjoinRootCarrier 𝓜 c) y addCasesSym wittVector_122 ((elimInr_9 e₀).coeff 0) hNatDegreeIdentity hSubfieldIdentity_16 hEvalEqPolynomial_2 hElimInrIdentity
      (by rw [hFrameIdentity_4]; exact gcongrInProof hAevalEqAlgebraMap_6 (by omega)) hWittVectorIdentity_3
  set hMvPolynomialSpecialises : WittVector p (AdjoinRootCarrier 𝓜 c) := ↑hD.unit⁻¹ with hHahnSeriesIdentity_2
  have hDD : D * hMvPolynomialSpecialises = 1 := hD.mul_val_inv
  have hCoeffIdentity_29 : hMvPolynomialSpecialises.coeff 0 = u := by
    apply hD0.mul_left_cancel
    rw [hCoeffEqMulValInv, ← WittVector.mul_coeff_zero, hDD, WittVector.one_coeff_zero]
  set q : Polynomial (WittVector p (AdjoinRootCarrier 𝓜 c)) := Polynomial.C D * Polynomial.X - 1 with hq
  have hPolynomialIntegral : q.natDegree ≤ 1 := by rw [hq]; compute_degree
  have hCoeffEqMvPolynomial : ∀ k, UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y g (q.coeff k) := by
    intro k
    have hDy : UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y g D := derivationInProof_19 y cUImpl hEvalIdentity_19 hcyImpl hTy' _ hHTy_2.1
    rw [hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one, sub_eq_add_neg]
    have hA' : UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y g (if k = 1 then D else 0) := by
      split_ifs
      · exact hDy
      · simpa using hSubfieldIdentity_6 0
    have hB' : UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y g (if k = 0 then 1 else 0) := by
      split_ifs
      · simpa using hSubfieldIdentity_6 1
      · simpa using hSubfieldIdentity_6 0
    exact (hWittVector_18 g _ _ hA' (hWittVector_18 g _ _ hB' hB').2).1
  have hEvalEqMvPolynomial : q.eval hMvPolynomialSpecialises = 0 := by simp [hq, hDD]
  have hPolynomialIdentity_21 : u * ((Polynomial.derivative q).eval hMvPolynomialSpecialises).coeff 0 = 1 := by
    simp [hq, mul_comm u, hCoeffEqMulValInv]
  have hSubfieldIdentity_15 : UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y c₂ hMvPolynomialSpecialises :=
    hR₂ p (PrimeFieldClosure p) _ (AdjoinRootCarrier 𝓜 c) y q hMvPolynomialSpecialises u hPolynomialIntegral hCoeffEqMvPolynomial hEvalEqMvPolynomial hPolynomialIdentity_21
      (by rw [hCoeffIdentity_29]; exact gcongrInProof huy hg1) (gcongrInProof huy hg1)
  have hvy : ∀ f, UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n y (c₂ + (g + g * c₁) : ℕ) (elimInr_9 f) := by
    intro f
    have e : elimInr_9 f = hMvPolynomialSpecialises * evalDerivation cUImpl hEvalIdentity_19 wittVector_122 (𝓜.el f) := by
      rw [← hElimInr.2.2 f, ← mul_assoc, mul_comm hMvPolynomialSpecialises, hDD, one_mul]
    rw [e]
    exact hHmono_16 _ _ _ _ hSubfieldIdentity_15 (castOnePowZero y cUImpl hEvalIdentity_19 hcyImpl hTy' (𝓜.el f) (hHTy f) hSubfieldIdentity_9)
  have hAlgebraicNumbersDivisibility : ev (PrimeFieldClosure p) _ elimInr_9 P ∈ UniformlyEncardCondition.submoduleInProof_17 p (PrimeFieldClosure p) n y (((c₂ + (g + g * c₁)) * g : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact hsub Φ elimInr_9 _ g hvy ⟨P, hP, rfl⟩
  have hDx : UniformlyEncardCondition.OfEquivEquivCondition p (PrimeFieldClosure p) n x g (WittVector.teichmuller p (D.coeff 0)) :=
    wittVectorTeichmuller_2 (derivationInProof_19 x cUImpl hEvalIdentity_19 hcx hEvalGtInl _ hHTy_2.1)
  have hclImpl := UniformlyEncardCondition.submoduleMemMap p (PrimeFieldClosure p) n (Option (Fin s)) (AdjoinRootCarrier 𝓜 c) x (D.coeff 0) u g
    ((c₂ + (g + g * c₁)) * g) hn hCoeffEqMulValInv hDx _ hAlgebraicNumbersDivisibility
  set ω : Fin 𝓜.W.natDegree → idealMvPowerSeries (PrimeFieldClosure p) (fun _ : Fin s => n) := fun k =>
    derivationInProof_2 (fun g => (C ((c g).coeff 0) : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n)) (𝓜.W.coeff k) with hω
  have hSubmoduleDepEqBy_8 : ∀ k, ω k ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (g * ((p : ℝ) / p ^ n)) := by
    intro k
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq' : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
    refine depIffSupport.2 fun d hd => (depIffSupport.1 (derivationMemSubmoduleDep hn _ _) d hd).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hBMemW.2 k).1) hq'
  have hSubfieldGtCoeff : ∀ k : ℕ, ev (PrimeFieldClosure p) _ hEvalIdentity_19 (derivationInProof_2 (fun g => (C ((c g).coeff 0) : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n)) (𝓜.W.coeff k)) =
        derivationInProof_2 (adjoinRootAlgebraMap 𝓜 c ∘ coeffInProof_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithmeticInProof_56 p s) (𝓜.W.coeff k) := by
    intro k
    rw [← AlgHom.coe_toRingHom, wittVectorEqDerivation]
    have e1 : ((ev (PrimeFieldClosure p) (fun _ : Fin s => n) hEvalIdentity_19 : idealMvPowerSeries (PrimeFieldClosure p) (fun _ : Fin s => n) →+* AdjoinRootCarrier 𝓜 c) ∘
        fun g => (C ((c g).coeff 0) : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n)) = adjoinRootAlgebraMap 𝓜 c ∘ coeffInProof_3 c := by
      funext i; simp [coeffInProof_3, algebraMapIdentity_60]
    have e2 : ((ev (PrimeFieldClosure p) (fun _ : Fin s => n) hEvalIdentity_19 : idealMvPowerSeries (PrimeFieldClosure p) (fun _ : Fin s => n) →+* AdjoinRootCarrier 𝓜 c) ∘
        fun l => (X ⟨(l, 0), hn⟩ : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n)) = adjoinRootAlgebraMap 𝓜 c ∘ arithmeticInProof_56 p s := by
      funext l
      simp [ev, hEvalIdentity_19, wittVector_32, arithmeticInProof_56]
      exact MvPolynomial.aeval_X _ _
    rw [e1, e2]
  have hθ : realInProof_3 ^ 𝓜.W.natDegree = -∑ k : Fin 𝓜.W.natDegree, ev (PrimeFieldClosure p) _ hEvalIdentity_19 (ω k) * realInProof_3 ^ (k : ℕ) := by
    have h0 := evalDerivationEqZero 𝓜 c
    rw [evalDerivation, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, 𝓜.monic.1.coeff_natDegree,
      map_one, one_mul] at h0
    simp only [hω, hSubfieldGtCoeff]
    rw [← Finset.sum_range (fun k => derivationInProof_2 (adjoinRootAlgebraMap 𝓜 c ∘ coeffInProof_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithmeticInProof_56 p s)
      (𝓜.W.coeff k) * realInProof_3 ^ k)]
    linear_combination h0
  obtain ⟨A, hA, hMvPolynomialIdentity_6⟩ := zMemIsReduced ω hSubmoduleDepEqBy_8 hθ hclImpl
  refine ⟨A, fun j => depIffSupport.2 fun d hd => (depIffSupport.1 (hA j) d hd).trans ?_, fun S _ _ T Θ v hptImpl => ?_⟩
  · have h := hbound
    have h' : ((g : ℝ) + 1) * (((g + 1) * ((c₂ + (g + g * c₁)) * g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by
      exact_mod_cast h
    exact h'
  rcases subsingleton_or_nontrivial S with hS' | hS'
  · exact Subsingleton.elim _ _
  have : CharP S p := charPInProof (algebraMap (PrimeFieldClosure p) S)
  obtain ⟨φ, hφ, hAevalIdentity_50⟩ := hwEqZero 𝓜 c hptImpl
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g) with hcSImpl
  have hf : ∀ k, φ (algebraMap (PrimeFieldClosure p) (AdjoinRootCarrier 𝓜 c) k) = algebraMap (PrimeFieldClosure p) S k := fun k => by
    rw [← algebraMapIdentity_60, hφ, eval₂_C]
  have hP' : WittVector.map φ ∘ cUImpl = cS := by
    funext g; ext j; simp [cUImpl, wittVector_31, cS, WittVector.map_coeff, hf]
  have hC : WittVector.map φ ∘ hEvalIdentity_19 = T := by
    funext i; ext j; simp [hEvalIdentity_19, wittVector_32, WittVector.map_coeff, hφ]
  have hS2 := isPoint 𝓜 (WittVector.map φ) hElimInr
  rw [hP', hC] at hS2
  have hΘ : WittVector.map φ wittVector_122 = Θ := by
    refine bEqA (𝓜.W.map (derivationInProof_2 cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact hptImpl.2.1
    · rw [Polynomial.eval_map]; exact hS2.2.1
    · rw [WittVector.map_coeff, hFrameIdentity_4, hAevalIdentity_50]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have hLeTransIdentity_17 : AevalCondition_2 I cS := mvPolynomialAeval_2 (WittVector.map (algebraMap (PrimeFieldClosure p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v hLeTransIdentity_17 hptImpl.1 hptImpl.2.1 hptImpl.2.2).1).map
        WittVector.constantCoeff
  have hvImpl : (fun f => WittVector.map φ (elimInr_9 f)) = v := by
    funext f
    apply hptImpl.1.mul_left_cancel
    rw [hptImpl.2.2 f]
    have := hS2.2.2 f
    rw [hΘ] at this
    exact this
  have hD' : φ (D.coeff 0) = (derivationInProof_2 cS T 𝓜.dl).coeff 0 := by
    rw [← WittVector.map_coeff, denInProof_12, wittVectorEqDerivation, hP', hC]
  have key := congrArg φ hMvPolynomialIdentity_6
  simp only [map_mul, map_pow, map_sum] at key
  rw [hD', hAevalIdentity_50, ← aevalIdentity_11 φ hf elimInr_9 P, hvImpl] at key
  simp only [← aevalIdentity_11 φ hf hEvalIdentity_19, show (fun l => WittVector.map φ (hEvalIdentity_19 l)) = T from hC] at key
  exact key

end Arithmetic.V.GrowthSteps
