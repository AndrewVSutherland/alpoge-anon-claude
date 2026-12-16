module
public import P.FixedDegreeWittMethod.BlowupSubstitution.SupportMonomial

@[expose] public section

noncomputable section
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.Core
namespace Arithmetic.WittVectorMethod.BlowupSubstitution

def logPowBound_2 (s g ρ powBoundInProof_14 : ℕ) : ℕ := Nat.log 2 (100 * powBoundInProof_14 * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s) + 1

theorem powBoundStrictBound (s g ρ powBoundInProof_14 : ℕ) :
    100 * powBoundInProof_14 * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ logPowBound_2 s g ρ powBoundInProof_14 :=
  Nat.lt_pow_succ_log_self (by norm_num) _

theorem rMemSubmoduleDep_3 {γ Φ B : Type} {s A l c W D₀ g ρ m : ℕ} (𝓜 : ModelInProof γ s Φ B) (𝒜 : algIcc γ Φ B s A)
    (hA : RenameInlCondition 𝓜 l c W D₀ 𝒜) (κ : γ → ℤ) (hκ : 𝓜.ValuationConditionConjCondition κ) (p : ℕ) [Fact p.Prime] {𝒜' : Type}
    [CommRing 𝒜'] (M : GenFrRootJacData ℤ 𝒜' s g ρ Φ B) (hfr : ∀ β i, M.fr β i = 𝓜.fr β i) (oneLeExpExp : M.root = 𝓜.root)
    (hGenIdentity : ∀ β, M.existsMatrixTrace β = M.gen (𝓜.primrecGtUnpair_2 β))
    (hχ : ∀ (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p (m + 1) S)
      (Θ : TruncatedWittVector p (m + 1) S), IsUnit (polynomialAlgebraicNumbers κ T 𝓜.dl) → subInProof_4 κ T Θ 𝓜.W = 0 →
      ∃ χ : 𝒜' →+* TruncatedWittVector p (m + 1) S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
        ∀ f, polynomialAlgebraicNumbers κ T 𝓜.dl * χ (M.gen f) = subInProof_4 κ T Θ (𝓜.el f))
    (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin s => m + 1) (f : icc_4 B s A) (κ' : ℕ)
    (hloc : M.MvPolynomialElimCondition p (ResidueGeometry.PrimeFieldClosure p) (Int.castRingHom _) l m (D₀ * p ^ m) κ' Q f.1 f.addSubmonoidIffCoeff f.inlEqOne
      (f.minNatAbsInProof l c W * p ^ m)) :
    ∃ R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1,
      R ∈ submoduleDep p _ _ 1 ((1 * ((D₀ * p ^ m : ℕ) : ℝ) + κ') / (p : ℝ) ^ m) ∧
      R ∈ submoduleDep p _ _ (Sum.elim 0 1) ((0 * ((D₀ * p ^ m : ℕ) : ℝ) + κ') / (p : ℝ) ^ m) ∧
      𝒜.SubfieldWittVectorCondition κ p (m + 1) f Q R := by
  obtain ⟨subalgebraInProof_9, hRD, hTrdegEqBy_2, lastInProof_6⟩ := hloc
  refine ⟨supportMonomial_34 (D₀ * p ^ m) subalgebraInProof_9, supportMonomialMemSubmoduleDep_2 p _ _ subalgebraInProof_9 hRD hTrdegEqBy_2 1 1 le_rfl (fun _ => rfl)
    (fun _ => ⟨zero_le_one, le_rfl⟩), supportMonomialMemSubmoduleDep_2 p _ _ subalgebraInProof_9 hRD hTrdegEqBy_2 (Sum.elim 0 1) 0 zero_le_one
    (fun _ => rfl) (fun _ => ⟨zero_le_one, le_rfl⟩), ?_⟩
  intro S _ _ x Θ Y Z β hD hW hY hZImpl hβ
  have hD0 : IsUnit (polynomialAlgebraicNumbers κ (fun v => (x v).coeff 0) 𝒜.D) := by rwa [← coeffIdentity_167]
  obtain ⟨hu0, rEqZero⟩ := hA.2.2.2.2 κ S (fun v => (x v).coeff 0) (Θ.coeff 0)
  obtain ⟨hValueNeZero_26, hx0⟩ := hu0.1 hD0
  obtain ⟨SubDegCondition, countInProof, matrixFromBlocks, hIndepEqIdealCondition, hIndepEqIdealCondition_2, IndepConditionColIdentityCondition⟩ := rEqZero f
  have hPolynomialGtAlgebraMap : subInProof_4 κ (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) 𝓜.W = 0 := by
    have h := hW 0 (Nat.succ_pos m)
    rw [coeffIdentity_159, hA.2.1, renameEqInl, WittVector.zero_coeff] at h
    exact h
  have hDt : IsUnit (polynomialAlgebraicNumbers κ (fun v => WittVector.truncate (m + 1) (x v)) 𝒜.D) := by
    rw [← coeEvalEvalGt]
    exact isUnitWittVector_3 (K := ResidueGeometry.PrimeFieldClosure p) m hD
  obtain ⟨hut, hft⟩ := hA.2.2.2.2 κ (TruncatedWittVector p (m + 1) S) (fun v => WittVector.truncate (m + 1) (x v))
    (WittVector.truncate (m + 1) Θ)
  obtain ⟨hdltImpl, -⟩ := hut.1 hDt
  obtain ⟨-, -, -, -, GcdCondition_2, hZeroGeIdentity⟩ := hft f
  have hWt : subInProof_4 κ (fun i => WittVector.truncate (m + 1) (x (.inl i))) (WittVector.truncate (m + 1) Θ) 𝓜.W = 0 := by
    have h := wittVectorIdentity_29 hW
    rw [polynomialHomEvalGt, map_zero, hA.2.1, renameEqInl] at h
    exact h
  obtain ⟨χ, hAdjoinRootEqCoeff, hMapIntCastIdentity_2⟩ := hχ S (fun i => WittVector.truncate (m + 1) (x (.inl i))) (WittVector.truncate (m + 1) Θ)
    hdltImpl hWt
  have hG : ∀ a, polynomialAlgebraicNumbers κ (fun i => (x (.inl i)).coeff 0) 𝓜.dl * (χ (M.gen a)).coeff 0 =
      subInProof_4 κ (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) (𝓜.el a) := by
    intro a
    have h := congrArg (fun y => TruncatedWittVector.coeff 0 y) (hMapIntCastIdentity_2 a)
    simp only [coeffIdentity_202] at h
    rw [← coeEvalEvalGt (WittVector.truncate (m + 1)) κ (fun i => x (.inl i)) 𝓜.dl,
      ← polynomialHomEvalGt (WittVector.truncate (m + 1)) κ (fun i => x (.inl i)) Θ (𝓜.el a), wittVectorEqCoeff_35,
      wittVectorEqCoeff_35, coeffIdentity_167, coeffIdentity_159] at h
    exact h
  obtain ⟨-, hinv, -⟩ := hκ S (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) (fun a => (χ (M.gen a)).coeff 0) hValueNeZero_26 hPolynomialGtAlgebraMap hG
  have hY0Impl : ∀ i, polynomialAlgebraicNumbers κ (fun v => (x v).coeff 0) 𝒜.D * Y i =
      subInProof_4 κ (fun v => (x v).coeff 0) (Θ.coeff 0) (𝒜.y f i) := by
    intro i
    have h := hY i
    rwa [coeffIdentity_167, coeffIdentity_159] at h
  have hZ0 : ∀ i, polynomialAlgebraicNumbers κ (fun v => (x v).coeff 0) 𝒜.D * (Z i).coeff 0 =
      subInProof_4 κ (fun v => (x v).coeff 0) (subInProof_4 κ (fun v => (x v).coeff 0) (Θ.coeff 0) (𝒜.polynomialMvPolynomial f i)) (𝒜.zzImpl f i) := by
    intro i
    have h := hZImpl i 0 (Nat.succ_pos m)
    rwa [WittVector.mul_coeff_zero, coeffIdentity_167, coeffIdentity_159, coeffIdentity_159] at h
  have isNilpotentInProof_22 : (Z none).coeff 0 = (x (.inr (f, false))).coeff 0 := by
    have h := hZ0 none
    rw [(hA.2.2.1 f).2, valueEqZero_719] at h
    exact yEqP_2 hD0 h hIndepEqIdealCondition_2
  have hYLeS : Y (.inr (.inl ())) = (x (.inr (f, true))).coeff 0 := yEqP_2 hD0 (hY0Impl _) countInProof
  have hLamIdentity : ∀ a, Y (.inl a) = (x (.inr (f, true))).coeff 0 * (χ (M.gen a)).coeff 0 :=
    fun a => yEqMul_2 hD0 hValueNeZero_26 (hY0Impl _) (SubDegCondition a) (hG a)
  have filterInProof_54 : (x (.inr (f, true))).coeff 0 ^ D₀ * (x (.inr (f, false))).coeff 0 ^ f.minNatAbsInProof l c W * β =
      (χ (M.gen (𝓜.primrecGtUnpair_2 f.1))).coeff 0 ^ l := by
    have h := hβ
    rw [coeffIdentity_167, coeffIdentity_159] at h
    exact powIdentity_262 hD0 hValueNeZero_26 h hIndepEqIdealCondition (hG _)
  have ht : ∀ i, Y (.inr (.inr i)) * (Z (some i)).coeff 0 = (Z none).coeff 0 ^ f.inlEqOne := by
    intro i
    have hz := hZ0 (some i)
    rw [(hA.2.2.2.1 f i).2, renameEqInl] at hz
    rw [isNilpotentInProof_22]
    exact mulEqPow_34 (by omega) hD0 hValueNeZero_26 (hx0 _) (hY0Impl _) (matrixFromBlocks i) hz (IndepConditionColIdentityCondition i _) (hG _) (hG _)
      (hinv _).1
  have hMem_26 : WittVector.truncate (m + 1) (Z none) = WittVector.truncate (m + 1) (x (.inr (f, false))) := by
    have h := wittVectorIdentity_29 (hZImpl none)
    rw [(hA.2.2.1 f).2, valueEqZero_719, map_mul, coeEvalEvalGt, polynomialHomEvalGt, map_zero] at h
    exact yEqP_2 hDt h GcdCondition_2
  have hd : ∀ i, χ (M.gen (M.fr f.1 i)) * WittVector.truncate (m + 1) (Z none) ^ (-f.addSubmonoidIffCoeff i).toNat =
      WittVector.truncate (m + 1) (Z none ^ (f.addSubmonoidIffCoeff i).toNat * Z (some i)) := by
    intro i
    have h := wittVectorIdentity_29 (hZImpl (some i))
    rw [(hA.2.2.2.1 f i).2, map_mul, coeEvalEvalGt, polynomialHomEvalGt, polynomialHomEvalGt, renameEqInl] at h
    rw [hfr, map_mul, map_pow, hMem_26]
    exact powIdentity_404 hDt hdltImpl h (hZeroGeIdentity i _) (hMapIntCastIdentity_2 _)
  have hσ : ∀ c, χ (algebraMap ℤ 𝒜' c) = WittVector.truncate (m + 1)
      (WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) S) ((Int.castRingHom (WittVector p (ResidueGeometry.PrimeFieldClosure p))) c)) :=
    fun c => by simp
  have hmainImpl := lastInProof_6 S χ (Z none) (fun i => Z (some i)) (fun i => Y (.inr (.inr i))) hσ (isNilpotentInProof_22 ▸ hx0 _) ht hd
  have hQx : ev (ResidueGeometry.PrimeFieldClosure p) _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
      ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q :=
    aevalGt_5 (fun i j hj => by rw [oneLeExpExp, hfr, hAdjoinRootEqCoeff, wittVectorEqCoeff_36 _ hj]) Q
  rw [hQx, hGenIdentity, isNilpotentInProof_22] at hmainImpl
  have hWittVectorEqInr : (WittVector.teichmuller p (Y (.inr (.inl ())))).coeff 0 = (x (.inr (f, true))).coeff 0 := by
    rw [WittVector.teichmuller_coeff_zero, hYLeS]
  have hR : ev (ResidueGeometry.PrimeFieldClosure p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) (supportMonomial_34 (D₀ * p ^ m) subalgebraInProof_9) =
      (x (.inr (f, true))).coeff 0 ^ (D₀ * p ^ m) * aeval (Sum.elim (fun a => (χ (M.gen a)).coeff 0)
        (elimCoeff p (Z none) (fun i => Z (some i)) fun i => Y (.inr (.inr i)))) subalgebraInProof_9 := by
    simp only [ev]
    rw [aevalEqElimInr (D₀ * p ^ m) subalgebraInProof_9 hRD _ (fun a => (χ (M.gen a)).coeff 0)
      (elimCoeff p (Z none) (fun i => Z (some i)) fun i => Y (.inr (.inr i)))]
    · exact congrArg (· * _) (congrArg (· ^ (D₀ * p ^ m)) hWittVectorEqInr)
    · rintro (a | ⟨o, j⟩ | i)
      · show (WittVector.teichmuller p (Y (.inl a))).coeff 0 =
          (WittVector.teichmuller p (Y (.inr (.inl ())))).coeff 0 * (χ (M.gen a)).coeff 0
        rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, hYLeS, hLamIdentity]
      · cases o <;> rfl
      · show (WittVector.teichmuller p (Y (.inr (.inr i)))).coeff 0 = Y (.inr (.inr i))
        rw [WittVector.teichmuller_coeff_zero]
  rw [hR, Nat.add_sub_cancel]
  exact powIdentity_240 (hx0 _) hmainImpl filterInProof_54

end Arithmetic.WittVectorMethod.BlowupSubstitution

theorem Arithmetic.WittVectorMethod.BlowupSubstitution.arithmeticSubmoduleMatrix_82 : Arithmetic.WittVectorMethod.BlowupSubstitution.PrimeSubfieldCondition_41 := by
  intro hU hLF γ Φ B _ _ _ s 𝓜 hs
  obtain ⟨g, -, hUg⟩ := hU γ Φ B s 𝓜
  set c' := logPowBound_2 s g 𝓜.W.natDegree (Fintype.card B)
  have hc' : 1 ≤ c' := by
    show 1 ≤ logPowBound_2 s g 𝓜.W.natDegree (Fintype.card B)
    unfold logPowBound_2
    omega
  refine ⟨4 * c', 27 * g * s ^ 2 * (4 * c'), by omega, fun l A 𝒜 hA κ hκ p _ hp hLamMembership => ?_⟩
  obtain ⟨𝒜', _, M, hfr, oneLeExpExp, hGenIdentity, hχ⟩ := hUg κ hκ
  have : DecidableEq B := Classical.decEq B
  obtain ⟨Q, hAevalGtElim, hDegreeEqWithBot, hSupportMatrixEqBy⟩ := hLF p ℤ 𝒜' Φ B s g 𝓜.W.natDegree l c' M (Int.castRingHom _) hs hp
    (powBoundStrictBound _ _ _ _)
  have hpmImpl : (0 : ℝ) < (p : ℝ) ^ 2 ^ l := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have key : ∀ f : icc_4 B s A, ∃ R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1,
      R ∈ submoduleDep p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      R ∈ submoduleDep p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      𝒜.SubfieldWittVectorCondition κ p (2 ^ l + 1) f Q R := by
    intro f
    have hlocal : M.MvPolynomialElimCondition p (ResidueGeometry.PrimeFieldClosure p) (Int.castRingHom _) l (2 ^ l)
        (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q f.1 f.addSubmonoidIffCoeff
        f.inlEqOne (f.minNatAbsInProof l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) := by
      by_cases hk : f.2.1 = 0
      · have hWittVectorIdentity_2 : f.inlEqOne = 0 := by simp [icc_4.inlEqOne, hk]
        by_cases he : f.addSubmonoidIffCoeff = 0
        · have hN : f.minNatAbsInProof l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') = 0 := by
            simp [icc_4.minNatAbsInProof, hk,      he]
          rw [hWittVectorIdentity_2, hN, zero_mul, he]
          exact (hSupportMatrixEqBy f.1).1
        · have hN : f.minNatAbsInProof l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') =
              min (l + 4 * c' + ∑ i,        (f.addSubmonoidIffCoeff i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') := by
            simp [icc_4.minNatAbsInProof, hk,      he]
          rw [hWittVectorIdentity_2, hN]
          refine (hSupportMatrixEqBy f.1).2.1 f.addSubmonoidIffCoeff ?_
          obtain ⟨i, hi⟩ := Function.ne_iff.1 he
          refine ⟨i, fun hdvd => hi (Int.eq_zero_of_abs_lt_dvd hdvd ?_)⟩
          have hb := (f.2.2 i).2
          have hA' : (A : ℤ) < p := by      exact_mod_cast hLamMembership
          rw [abs_lt]
          simp only [icc_4.addSubmonoidIffCoeff]
          constructor <;> linarith [hb.1,   hb.2]
      · have hWittVectorIdentity_2 : f.inlEqOne = 1 := by simp [icc_4.inlEqOne, hk]
        have hN : f.minNatAbsInProof l (4 * c') (2   ^ l * s * (l + 4 * c') + 4 * c') = 2 ^ l * s * (l + 4 * c') + 4 * c' := by
          simp [icc_4.minNatAbsInProof, hk]
        rw [hWittVectorIdentity_2, hN]
        exact (hSupportMatrixEqBy f.1).2.2 f.addSubmonoidIffCoeff
    obtain ⟨R, h1, h2, h3⟩ := rMemSubmoduleDep_3 𝓜 𝒜 hA κ hκ p M hfr oneLeExpExp hGenIdentity (hχ p (2 ^ l + 1)) Q f _ hlocal
    refine ⟨R, ?_, ?_, h3⟩
    · convert h1 using 2
      rw [eq_div_iff hpmImpl.ne']
      push_cast
      ring
    · convert h2 using 2
      rw [eq_div_iff hpmImpl.ne']
      push_cast
      ring
  choose R hR using key
  refine ⟨Q, R, hAevalGtElim, ?_, hR⟩
  refine depIffSupport.2 fun e he => (depIffSupport.1 hDegreeEqWithBot e he).trans (Nat.cast_le.2 ?_)
  have h1 : s * (l + 4 * c' + 1) ≤ 2 * (s * (l + 4 * c')) := by nlinarith
  have h2 : s * (l + 4 * c') ≤ 2 ^ l * s * (l + 4 * c') := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  linarith
