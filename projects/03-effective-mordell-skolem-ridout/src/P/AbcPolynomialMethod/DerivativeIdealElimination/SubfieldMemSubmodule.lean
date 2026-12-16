module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.MinConditionCondition
public import P.AbcPolynomialMethod.DerivativeIdealElimination.MulMemDep
import P.AbcPolynomialMethod.DerivativeIdealElimination.NumberFieldEqOne

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

private theorem mulBoundInProof_86 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {M N M' N' : Submodule K (idealMvPowerSeries K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

theorem subfieldEqGrpOver {p : ℕ} [Fact p.Prime] {n R : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (B : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) :
    subfieldInProof_27 p n R (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K * B) =
      grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1) : MvPolynomial (ArithmeticRothCarrier R) ℤ)) ^ K *
        subfieldInProof_27 p n R B := by
  have hn0Impl : 0 < n := hn
  have hu : subfieldInProof_27 p n R (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1)) =
      grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (Sum.inl 1)) := by
    rw [grpOver, grpOver, aeval_X, aeval_X, FinsuppWeightTheory.aevalIdentityEqZero (p := p) (dep := arithmeticRoth_2 n) ⟨((1 : Fin 2), 0), hn0Impl⟩,
      FinsuppWeightTheory.aevalIdentityEqZero (p := p) (dep := fun _ : ArithmeticRothCarrier R => n) ⟨((Sum.inl 1 : ArithmeticRothCarrier R), 0), hn0Impl⟩]
    simp only [map_pow, subfieldInProof_27]
    exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
  rw [map_mul, map_pow, hu, map_X]

theorem subfieldMemSubmodule (hS : PrimeMvPolynomialCondition_34) (hY : PrimeMvPolynomialCondition_31) (hE : PrimeMvPolynomialCondition_28) (h6Impl : PrimeWittVectorCondition_19) (h5 : PrimeWittVectorCondition_18)
    {p : ℕ} [Fact p.Prime] {n d k R K g e t₀ ν : ℕ} {lam s M γ₁ : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    {α β : Fin d → WittVector p (ResidueGeometry.PrimeFieldClosure p)} {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)} {τ : ArithmeticRothCarrier R → ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (depInProof_134 : ∀ j < n, (wittVectorSubfield_2 p n F).coeff j = (∏ i, wittVectorSubfield p n (α i) (β i)).coeff j)
    (hprim : ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hind : ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ : Q ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 e)
    (hQMemSubfield : ∀ i, Q ∈ idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n (α i) (β i)) ν)
    (hK : (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk : K + e ≤ k) (aevalCoeff_5 : R * (K + e) ≤ k) (ht₀ : 3 ≤ t₀) (hlam : 0 ≤ lam) (hs : 0 ≤ s)
    (hM : 0 ≤ M) (hMdImpl : M ≤ d * (1 + s)) (hτ : ∀ l, 0 ≤ τ l) (inlInProof_57 : τ (Sum.inl 0) ≤ (1 + s) * lam)
    (hτ1 : τ (Sum.inl 1) ≤ (1 + s) * lam) (hτ2 : τ (Sum.inl 2) ≤ M * lam)
    (I : ProjectiveVarietiesCondition (arithmeticRoth_2 n)) (hI : (t₀ : ℝ) + asIdealEqP p 1 I ≤ ν) :
    ∃ P ∈ null p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_19 p n R F) τ
        (arithmeticRoth_18 (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) γ₁)
        (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_185 R j f)) ^
          elimInProof_48 R (n - 1) K g t₀ j f) 1,
      subfieldInProof_27 p n R (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K * D p (ResidueGeometry.PrimeFieldClosure p) I Q) - P ∈
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (K + e) (subfieldInProof_19 p n R F) *
          submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 (K + e) := by
  have h0 : ∀ l, 1 ≤ arithmeticRoth_2 n l := fun _ => hn
  have hDegreeOfIdentity : 0 ≤ asIdealEqP p 1 I := degreeNonneg (fun _ => zero_le_one) I
  have hk' : (K : ℝ) + e ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hDl : ∀ i, D p (ResidueGeometry.PrimeFieldClosure p) I Q ∈
      idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n (α i) (β i)) (t₀ : ℝ) := by
    intro i
    have := h5 p n (α i) (β i) Q ν ((ν : ℝ) - t₀) I (hQMemSubfield i) (by linarith)
    rwa [sub_sub_cancel] at this
  have hDe : D p (ResidueGeometry.PrimeFieldClosure p) I Q ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 ((e : ℝ) - asIdealEqP p 1 I) :=
    depMembership_10 I hQ
  have hA : grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K * D p (ResidueGeometry.PrimeFieldClosure p) I Q ∈
      idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield_2 p n F) (t₀ : ℝ) := by
    rw [depIdentity_73 depInProof_134]
    have hMulLeOne_2 := h6Impl p n d t₀ α β (D p (ResidueGeometry.PrimeFieldClosure p) I Q) ((e : ℝ) - asIdealEqP p 1 I) hn hd hprim hind hDe hDl
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ hMulLeOne_2
  have hIsIntegralIdentity : grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 (K : ℝ) := by
    rw [← map_pow]
    exact grpOverMemSubmoduleDep h0 (isHomogeneous_X_pow _ _)
  have hMatrixNonneg := mulMemDep_3 hIsIntegralIdentity hDe
  obtain ⟨P, hP, hR⟩ := hS p n d (K + e) t₀ R F _ _ lam s M τ hn hd hF hMatrixNonneg (by push_cast; linarith) hA hlam hs hM
    hMdImpl hτ inlInProof_57 hτ1 hτ2
  rw [Nat.cast_add] at hP hR
  obtain ⟨hP', hSubringGtMvPolynomial⟩ := Submodule.mem_inf.1 hP
  obtain ⟨hP1, hSubmoduleMemInf⟩ := Submodule.mem_inf.1 hP'
  refine ⟨P, ?_, hR⟩
  have coneInProof_46 : P ∈ submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 (k : ℝ) :=
    depIffSupport.2 fun a ha => (depIffSupport.1 hP1 a ha).trans hk'
  have hEle : (K : ℝ) + ((e : ℝ) - asIdealEqP p 1 I) ≤ (K : ℝ) + e := by linarith
  have hPMemSubmoduleDep : P ∈ submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) τ
      (lam * ((1 + s) * ((K : ℝ) + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) :=
    depIffSupport.2 fun a ha => (depIffSupport.1 hSubmoduleMemInf a ha).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hEle (by linarith)) _) hlam)
  have realInProof_64 : subfieldInProof_27 p n R (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K * D p (ResidueGeometry.PrimeFieldClosure p) I Q) - P ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_19 p n R F) * submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 k :=
    mulBoundInProof_86 (unfoldSubmoduleLe _ hk) (fun x hx => depIffSupport.2 fun a ha => (depIffSupport.1 hx a ha).trans hk') hR
  have hB : subfieldInProof_27 p n R (D p (ResidueGeometry.PrimeFieldClosure p) I Q) ∈
      submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 ((k - K : ℕ) : ℝ) := by
    have hle : (e : ℝ) - asIdealEqP p 1 I ≤ ((k - K : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      linarith
    exact SigDepTheory.renameMemSubmoduleDep (φ := inlCastSucc R) (fun _ => rfl)
      (depIffSupport.2 fun a ha => (depIffSupport_2.1 hDe a ha).le.trans hle)
  have minimalPeriodInProof : P ∈ (Submodule.span (ResidueGeometry.PrimeFieldClosure p)
      {grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 3) : MvPolynomial (ArithmeticRothCarrier R) ℤ)) ^ K} ⊔
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_19 p n R F)) * submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 k := by
    have h1 := hY p n k R K F _ hn (by omega) hB
    rw [← subfieldEqGrpOver hn] at h1
    have h2 := sub_mem h1 (mulBoundInProof_86 le_sup_right le_rfl realInProof_64)
    rwa [sub_sub_cancel] at h2
  have hg : ((t₀ - 2 : ℕ) : ℝ) + 1 = (t₀ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have boundedDegree_141 : P ∈ submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 ((K : ℝ) + e) ⊓
      submoduleDep_3 p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (inlInProof_24 R) (((t₀ - 2 : ℕ) : ℝ) + 1) := by
    rw [hg]
    exact Submodule.mem_inf.2 ⟨hP1, hSubringGtMvPolynomial⟩
  have naturalInProof_42 : ∀ e' : Fin R, ((e' : ℕ) + 1 : ℝ) * ((K : ℝ) + e) ≤ k := fun e' => by
    have h1 : ((e' : ℕ) + 1) * (K + e) ≤ k := (Nat.mul_le_mul_right _ e'.isLt).trans aevalCoeff_5
    exact_mod_cast h1
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨coneInProof_46, hPMemSubmoduleDep⟩,
    (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun e' => ?_⟩)⟩)
  · exact mulBoundInProof_86 le_sup_left le_rfl minimalPeriodInProof
  · have hU : grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p)
        (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_185 R 0 (Sum.inl 1))) ^
          elimInProof_48 R (n - 1) K g t₀ 0 (Sum.inl 1) = 1 := pow_zero _
    have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
      (1 : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticRothCarrier R => n)) coneInProof_46
    rw [one_mul] at h1
    simp only [hU]
    exact mulBoundInProof_86 (le_sup_left.trans le_sup_left) le_rfl h1
  · exact mulBoundInProof_86 le_sup_left le_rfl (hE p n k R F (t₀ - 2) e' _ P hn (naturalInProof_42 e') boundedDegree_141)

end Arithmetic.Roth
