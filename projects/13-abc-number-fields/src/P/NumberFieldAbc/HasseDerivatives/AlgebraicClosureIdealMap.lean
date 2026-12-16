import P.NumberFieldAbc.HasseDerivatives.WittVector2
import P.NumberFieldAbc.HasseDerivatives.LevelMap

section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.WittTaylorExpansion
  Arithmetic.V.GrowthSteps.WittVectorCondition
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

private theorem derivationMemSubmoduleDep {p : ℕ} [Fact p.Prime] {γ : Type} {s n : ℕ} (hn : 0 < n)
    (c₀ : γ → PrimeFieldClosure p)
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
      change (X ⟨(l, 0), hn⟩ : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n) ∈ submoduleDep p _ (PrimeFieldClosure p) 1
          (((1 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
      have h := UniformlyEncardCondition.depMembership_6 p (PrimeFieldClosure p) n (η := Fin s) ⟨(l, 0), hn⟩
      simpa [natDegreeBound] using h

private theorem powBoundInProof_120 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : (b + 1) ^ 5 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticInProof
  calc (b + 1) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 5 ≤ 10 ^ 2).trans
          (Nat.pow_le_pow_left (by omega) 2))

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
    simpa [WittVector.constantCoeff_apply] using hD.map
        (WittVector.constantCoeff (p := p) (R := AdjoinRootCarrier 𝓜 c))
  set u : AdjoinRootCarrier 𝓜 c := ↑hD0.unit⁻¹ with hudef
  have hCoeffEqMulValInv : D.coeff 0 * u = 1 := hD0.mul_val_inv
  set x : Option (Fin s) → WittVector p (AdjoinRootCarrier 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p realInProof_3) hEvalIdentity_19 with hx
  set y : Option (Option (Fin s)) → WittVector p (AdjoinRootCarrier 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p u) x with hy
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
      (evalDerivation cUImpl hEvalIdentity_19 wittVector_122 a').coeff 0 = (evalDerivation cUImpl hEvalIdentity_19
          (WittVector.teichmuller p realInProof_3) a').coeff 0 := by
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
  have hSubfieldGtCoeff : ∀ k : ℕ, ev (PrimeFieldClosure p) _ hEvalIdentity_19 (derivationInProof_2
      (fun g => (C ((c g).coeff 0) : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n))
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
  refine ⟨A, fun j => depIffSupport.2 fun d hd => (depIffSupport.1 (hA j) d hd).trans ?_,
      fun S _ _ T Θ v hptImpl => ?_⟩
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

end

end

section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.WittTaylorExpansion Arithmetic.V.GrowthSteps.IsUnitIffExistsInvProdToListTheory
open Arithmetic.WittVectorMethod.Core (ModelInProof rowInProof)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section IsUnitIffExistsInvProdToListTheory
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ Unit)
  (c : γ → WittVector p (PrimeFieldClosure p)) (n : ℕ) (hn : 0 < n)

private theorem irreduciblePolynomial_2 (i : Fin (polynomialMvPolynomial_26 (polynomialMvPolynomial_12 𝓜 c)).length) :
    Fact (Irreducible (polynomialInProof_17 (PrimeFieldClosure p) s n (polynomialMvPolynomial_12 𝓜 c) hn i)) :=
  ⟨irreduciblePolynomial (PrimeFieldClosure p) s n (monicInProof_6 𝓜 c) hn i⟩

private abbrev AdjoinRootPolynomialCarrier (i : Fin (polynomialMvPolynomial_26 (polynomialMvPolynomial_12 𝓜 c)).length) : Type :=
  AdjoinRoot (polynomialInProof_17 (PrimeFieldClosure p) s n (polynomialMvPolynomial_12 𝓜 c) hn i)

private def subfieldInProof_82 (i : Fin (polynomialMvPolynomial_26 (polynomialMvPolynomial_12 𝓜 c)).length) :
    ArithmeticCarrier_8 (PrimeFieldClosure p) s n →ₐ[PrimeFieldClosure p] AdjoinRootPolynomialCarrier 𝓜 c n hn i :=
  ((Algebra.ofId (FractionRingCarrier (PrimeFieldClosure p) s n) (AdjoinRootPolynomialCarrier 𝓜 c n hn i)).restrictScalars (PrimeFieldClosure p)).comp
    (IsScalarTower.toAlgHom (PrimeFieldClosure p) (ArithmeticCarrier_8 (PrimeFieldClosure p) s n) (FractionRingCarrier (PrimeFieldClosure p) s n))

private def wittVectorSubfield_7 (i : Fin (polynomialMvPolynomial_26 (polynomialMvPolynomial_12 𝓜 c)).length) :
    Pt p (Fin s) (AdjoinRootPolynomialCarrier 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then subfieldInProof_82 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0

private theorem subfieldIdentity_15 (i : Fin (polynomialMvPolynomial_26 (polynomialMvPolynomial_12 𝓜 c)).length) :
    ev (PrimeFieldClosure p) (fun _ : Fin s => n) (wittVectorSubfield_7 𝓜 c n hn i) = subfieldInProof_82 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, wittVectorSubfield_7, w.2]
    rfl

private theorem injectiveSubfield_2 (i : Fin (polynomialMvPolynomial_26 (polynomialMvPolynomial_12 𝓜 c)).length) :
    Function.Injective (subfieldInProof_82 𝓜 c n hn i) := by
  have := irreduciblePolynomial_2 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (ArithmeticCarrier_8 (PrimeFieldClosure p) s n) (FractionRingCarrier (PrimeFieldClosure p) s n)
  exact (algebraMap (FractionRingCarrier (PrimeFieldClosure p) s n) (AdjoinRootPolynomialCarrier 𝓜 c n hn i)).injective h

private theorem levelMapEqSubfield (i : Fin (polynomialMvPolynomial_26 (polynomialMvPolynomial_12 𝓜 c)).length) :
    levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) = (subfieldInProof_82 𝓜 c n hn i).comp (depthInProof_2 (PrimeFieldClosure p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [levelMapImpl, wittVectorSubfield_7, hn, depthInProof_2, elimInr_2]

private theorem levelMapEqZero (i : Fin (polynomialMvPolynomial_26 (polynomialMvPolynomial_12 𝓜 c)).length) :
    ((polynomialMvPolynomial_32 (polynomialMvPolynomial_12 𝓜 c) i).map
      (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) :
        MvPolynomial (Fin s) (PrimeFieldClosure p) →+* AdjoinRootPolynomialCarrier 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) :
      MvPolynomial (Fin s) (PrimeFieldClosure p) →+* AdjoinRootPolynomialCarrier 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (mvPolynomialInProof_219 (PrimeFieldClosure p) s n hn) := by
    rw [levelMapEqSubfield]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _

end IsUnitIffExistsInvProdToListTheory

theorem algebraicClosureIdealMap : ModelIsAdmissibleCondition := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : mvPolynomialSubfield_2 𝓜 c = 0
  · refine ⟨0, fun _ => PrimeFieldClosure p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' carrierInProof v' h _ => ?_⟩
    exfalso
    have h0 : (derivationInProof_2 (wittVector_42 c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [derivationEqEval]
      change levelMapImpl T' (mvPolynomialSubfield_2 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := polynomialMvPolynomial_12 𝓜 c with circleMapInProof_6
  have hq : q.Monic := monicInProof_6 𝓜 c
  have inst : ∀ i, Fact (Irreducible (polynomialInProof_17 (PrimeFieldClosure p) s n q hn i)) := irreduciblePolynomial_2 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (AdjoinRootPolynomialCarrier 𝓜 c n hn i))
      (v : Pt p Φ (AdjoinRootPolynomialCarrier 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        IsPointWittVectorCondition 𝓜 p c (wittVectorSubfield_7 𝓜 c n hn i) Θ v := fun i =>
    coeffIdentity_26 𝓜 hM hc _ _
      (by
        rw [levelMapEqSubfield, AlgHom.comp_apply]
        intro h0
        have h1 : depthInProof_2 (PrimeFieldClosure p) s n hn (mvPolynomialSubfield_2 𝓜 c) = 0 :=
          injectiveSubfield_2 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (injectiveDepth (PrimeFieldClosure p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (polynomialMvPolynomial_12 𝓜 c).map (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) :
            MvPolynomial (Fin s) (PrimeFieldClosure p) →+* AdjoinRootPolynomialCarrier 𝓜 c n hn i) =
              (polynomialMvPolynomial_32 q i * polynomialMvPolynomial_7 q i).map (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) :
                MvPolynomial (Fin s) (PrimeFieldClosure p) →+* AdjoinRootPolynomialCarrier 𝓜 c n hn i) by rw [mulEqQ hq i],
          Polynomial.map_mul, Polynomial.eval_mul, levelMapEqZero, zero_mul])
  choose Θ v hFrameIdentity_4 hptImpl using hex
  let G : Option (Fin s) → MvPolynomial Φ (PrimeFieldClosure p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have hAevalConditionIdentity_2 : ∀ i, AevalCondition_2 I (wittVector_42 c (AdjoinRootPolynomialCarrier 𝓜 c n hn i)) := fun i =>
    mvPolynomialAeval_2 (WittVector.map (algebraMap (PrimeFieldClosure p) (AdjoinRootPolynomialCarrier 𝓜 c n hn i))) hc
  have hvalImpl : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (polynomialMvPolynomial_7 q i))) =
        ((polynomialMvPolynomial_7 q i).map (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn j) :
          MvPolynomial (Fin s) (PrimeFieldClosure p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (hAevalConditionIdentity_2 j) (hptImpl j).1 (hptImpl j).2.1 (hptImpl j).2.2
    have arithmeticSubmoduleMatrix_87 := (hCe _ _ _ _ _ (hAevalConditionIdentity_2 j) (hptImpl j).1 (hptImpl j).2.1 (hptImpl j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (wittVectorSubfield_7 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff arithmeticSubmoduleMatrix_87
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, aevalIdentity_87]
    rfl
  refine ⟨(polynomialMvPolynomial_26 q).length, AdjoinRootPolynomialCarrier 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, wittVectorSubfield_7 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (polynomialMvPolynomial_7 q i)),
    fun i => ⟨hptImpl i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [subfieldIdentity_15]; exact injectiveSubfield_2 𝓜 c n hn i
  · refine (polynomialLeNatDegree G hG _).trans ?_
    have hsym := optionEquivLeftLeAdd q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [circleMapInProof_6, polynomialMvPolynomial_12, Polynomial.coeff_map]
        exact (mvPolynomialLeTotalDegree_2 _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (polynomialMvPolynomial_32 q i) ≠ 0 := fun h =>
      (monicInProof_5 hq i).ne_zero
        ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (polynomialMvPolynomial_7 q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => monicInProof_5 hq k).ne_zero
        ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← mulEqQ hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [hvalImpl]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (hAevalConditionIdentity_2 i) (hptImpl i).1 (hptImpl i).2.1 (hptImpl i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, wittVectorEqLevelMap, ← Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← mulEqQ hq i, Polynomial.map_mul, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, hFrameIdentity_4 i, levelMapEqZero] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [polynomialMvPolynomial_7, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [hFrameIdentity_4 j]
      exact levelMapEqZero 𝓜 c n hn j
  · intro Ω' _ _ T' carrierInProof v' h hinj
    have hAevalConditionIdentity : AevalCondition_2 I (wittVector_42 c Ω') :=
      mvPolynomialAeval_2 (WittVector.map (algebraMap (PrimeFieldClosure p) Ω')) hc
    obtain ⟨matrixCarrier_5, v'', h'', hVH, hv''⟩ := pderivEqAeval 𝓜 hM hc hn h
    let μ : FractionRingCarrier (PrimeFieldClosure p) s n →ₐ[PrimeFieldClosure p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (ArithmeticCarrier_8 (PrimeFieldClosure p) s n) (FractionRingCarrier (PrimeFieldClosure p) s n) x) =
        ev (PrimeFieldClosure p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T').comp (depthInProof_2 (PrimeFieldClosure p) s n hn) = levelMapImpl T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, depthInProof_2, rename_X, levelMapImpl, aeval_X, ev]
        exact aeval_X _ _
    have hPolynomialGtAlgebraMap : (q.map (levelMapImpl T' : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* Ω')).eval (carrierInProof.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (wittVectorEqLevelMap c T' carrierInProof 𝓜.W).symm
    rw [← prodEqQ hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hPolynomialGtAlgebraMap
    obtain ⟨i, -, hi⟩ := hPolynomialGtAlgebraMap
    have hcomp : (μ : FractionRingCarrier (PrimeFieldClosure p) s n →+* Ω').comp (mvPolynomialInProof_219 (PrimeFieldClosure p) s n hn) =
        (levelMapImpl T' : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have oneLeExpExp : Polynomial.eval₂ (μ : FractionRingCarrier (PrimeFieldClosure p) s n →+* Ω') (carrierInProof.coeff 0)
        (polynomialInProof_17 (PrimeFieldClosure p) s n q hn i) = 0 := by
      rw [polynomialInProof_17, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (polynomialInProof_17 (PrimeFieldClosure p) s n q hn i) μ (carrierInProof.coeff 0) oneLeExpExp
    have hSubfieldIdentity_17 : ∀ x, χ (subfieldInProof_82 𝓜 c n hn i x) = ev (PrimeFieldClosure p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of oneLeExpExp
    have hAdjoinRootEqCoeff : χ (AdjoinRoot.root _) = carrierInProof.coeff 0 := AdjoinRoot.lift_root oneLeExpExp
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : AdjoinRootPolynomialCarrier 𝓜 c n hn i →+* Ω') ∘
        wittVector_42 c (AdjoinRootPolynomialCarrier 𝓜 c n hn i) = wittVector_42 c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : AdjoinRootPolynomialCarrier 𝓜 c n hn i →+* Ω') ∘ wittVectorSubfield_7 𝓜 c n hn i =
        wittVectorCoeff_2 n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, wittVectorSubfield_7, wittVectorCoeff_2]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true, WittVector.coeff_mk]
        rw [RingHom.coe_coe, hSubfieldIdentity_17, ev]
        exact aeval_X _ _
      · simp [hk]
    have hpushImpl := isPoint 𝓜 (WittVector.map (χ : AdjoinRootPolynomialCarrier 𝓜 c n hn i →+* Ω')) (hptImpl i)
    rw [hP, hT] at hpushImpl
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (PrimeFieldClosure p) Ω').injective p
    have hWittVectorIdentity_11 : WittVector.map (χ : AdjoinRootPolynomialCarrier 𝓜 c n hn i →+* Ω') (Θ i) = matrixCarrier_5 := by
      refine bEqA (𝓜.W.map (derivationInProof_2 (wittVector_42 c Ω') (wittVectorCoeff_2 n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact hpushImpl.2.1
      · rw [WittVector.map_coeff, hFrameIdentity_4 i, hVH]
        exact hAdjoinRootEqCoeff.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ hAevalConditionIdentity h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have hveq : WittVector.map (χ : AdjoinRootPolynomialCarrier 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← hWittVectorIdentity_11]
      exact hpushImpl.2.2 f
    rw [← hv'' f j hj, ← hveq, WittVector.map_coeff]
    rfl

end Arithmetic.V.GrowthSteps

end

end
