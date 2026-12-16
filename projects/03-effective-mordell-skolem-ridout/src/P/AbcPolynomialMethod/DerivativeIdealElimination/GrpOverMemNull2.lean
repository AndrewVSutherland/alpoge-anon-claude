module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.MinConditionCondition
public import P.AbcPolynomialMethod.DerivativeIdealElimination.MulMemDep
public import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
import P.AbcPolynomialMethod.DerivativeIdealElimination.NumberFieldEqOne

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

private theorem mulBoundInProof_86 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {M N M' N' : Submodule K (idealMvPowerSeries K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

theorem grpOverMemNull_2 (hB : MvPolynomialIsHomogeneousCondition_32) {p : ℕ} [Fact p.Prime] {n k R K e H δ t₀ : ℕ}
    {c lam s γ₀ : ℝ} {F : MvPolynomial (Fin 2) ℤ} {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)}
    {f : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)} {τ : ArithmeticRothCarrier R → ℝ} (hn : 1 ≤ n) (rEqZero : f ≠ 0)
    (hf : f.IsHomogeneous δ) (hδ : δ + K ≤ H) (hk : 5 * H + e ≤ k) (hQ : Q ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 e)
    (valuationSubringInProof_116 : grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) f ∈ idealDep p c Q)
    (h0 : ∀ I : ProjectiveVarietiesCondition (arithmeticRoth_2 n), asIdealEqP p 1 I ≤ c →
      ∃ P ∈ null p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_19 p n R F) τ (arithmeticRoth_18 γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_185 R j f)) ^
            elimInProof_48 R (n - 1) K (3 * H) t₀ j f) 1,
        subfieldInProof_27 p n R (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K * D p (ResidueGeometry.PrimeFieldClosure p) I Q) - P ∈
          submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (K + e) (subfieldInProof_19 p n R F) *
            submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 (K + e))
    (inlInProof_57 : τ (Sum.inl 0) ≤ (1 + s) * lam) (hτ1 : τ (Sum.inl 1) ≤ (1 + s) * lam) :
    grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
      null p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_19 p n R F) τ (arithmeticRoth_18 γ₀ (lam * (4 * H * (1 + s))))
        (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_185 R j f)) ^
          elimInProof_48 R (n - 1) K (3 * H) t₀ j f) 2 := by
  have hValueEqZero_15 : (5 * H + e : ℝ) ≤ k := by exact_mod_cast hk
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hn0Impl : 0 < n := hn
  have hGrpOverMembership_2 : ∀ l : ArithmeticRothCarrier R, grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X l) =
      X (⟨(l, 0), hn0Impl⟩ : elimInr fun _ : ArithmeticRothCarrier R => n) ^ p ^ (n - 1) := fun l => by
    rw [grpOver, aeval_X, FinsuppWeightTheory.aevalIdentityEqZero (p := p) (dep := fun _ : ArithmeticRothCarrier R => n) ⟨(l, 0), hn0Impl⟩]
    rfl
  have hEqImpl : ∀ ω : ArithmeticRothCarrier R → ℝ,
      grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
        submoduleDep_2 p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) ω (((2 * H : ℕ) : ℝ) * (ω (Sum.inl 0) + ω (Sum.inl 1))) :=
    fun ω => by
      rw [map_mul]
      exact powMemDep_2 (mulMemDep_3 (grpOverMemSubmoduleDep_17 ω (l := Sum.inl 0) hn) (grpOverMemSubmoduleDep_17 ω (l := Sum.inl 1) hn)) _
  have hembImpl : ∀ g : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p), subfieldInProof_27 p n R (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) g) =
      grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (rename (inlCastSucc R) g) := fun g => by
    have h : (subfieldInProof_27 p n R).comp (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p)) =
        (grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p)).comp (rename (inlCastSucc R)) := by
      refine algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, hGrpOverMembership_2,
        grpOver, aeval_X, FinsuppWeightTheory.aevalIdentityEqZero (p := p) (dep := arithmeticRoth_2 n) ⟨(i, 0), hn0Impl⟩, map_pow, subfieldInProof_27]
      exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
    exact DFunLike.congr_fun h g
  have hPMemSubmoduleDep_3 : ∀ {γ : ℝ} {P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)}, P ∈ submoduleDep p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 γ →
      subfieldInProof_27 p n R P ∈ submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 γ := fun hP =>
    SigDepTheory.renameMemSubmoduleDep (φ := inlCastSucc R) (fun _ => rfl) hP
  have hmono : ∀ {γ γ' : ℝ} {P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticRothCarrier R => n}, γ ≤ γ' →
      P ∈ submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 γ →
      P ∈ submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 γ' := fun h hP =>
    depIffSupport.2 fun a ha => (depIffSupport.1 hP a ha).trans h
  have core : ∀ a : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p), a.totalDegree ≤ 4 * H →
      subfieldInProof_27 p n R (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (a * (X 1 ^ (H - δ) * f))) ∈
        (submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_19 p n R F) ⊔
          null p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_19 p n R F) τ (arithmeticRoth_18 γ₀ (lam * (4 * H * (1 + s))))
            (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_185 R j f)) ^
              elimInProof_48 R (n - 1) K (3 * H) t₀ j f) 1) *
          submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 k := by
    intro a ha
    have hfe : grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) f ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 δ :=
      grpOverMemSubmoduleDep (fun _ => hn) hf
    have hspanImpl := rMemSubmodule hQ hfe valuationSubringInProof_116
    set c₀ := grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1 ^ (H - δ) * a) with hc₀
    have heq : grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (a * (X 1 ^ (H - δ) * f)) =
        c₀ * grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) f := by
      rw [hc₀, ← map_mul]
      congr 1
      ring
    rw [heq]
    generalize grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) f = B at hspanImpl ⊢
    induction hspanImpl using Submodule.span_induction with
    | zero => rw [mul_zero, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add c₀, map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm, map_smul]; exact Submodule.smul_mem _ r hx
    | mem x hx =>
      obtain ⟨I, hI, A, hA, rfl⟩ := hx
      obtain ⟨P, hP, hR⟩ := h0 I hI
      set C := subfieldInProof_27 p n R (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1 ^ (H - δ - K) * a) * A) with hC
      have hpowImpl : (X 1 : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) ^ (H - δ) = X 1 ^ K * X 1 ^ (H - δ - K) := by
        rw [← pow_add]
        congr 1
        omega
      have hsplit : subfieldInProof_27 p n R (c₀ * (D p (ResidueGeometry.PrimeFieldClosure p) I Q * A)) =
          subfieldInProof_27 p n R (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K * D p (ResidueGeometry.PrimeFieldClosure p) I Q) * C := by
        rw [hC, ← map_mul (subfieldInProof_27 p n R), hc₀, hpowImpl]
        congr 1
        simp only [map_mul, map_pow]
        ring
      have connectedComponentInInProof_2 : C ∈ submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 ((5 * H - K : ℕ) : ℝ) := by
        refine hPMemSubmoduleDep_3 (depIffSupport.2 fun b hb => (depIffSupport.1 (mulMemDep (grpOverMemSubmoduleDep_3 (fun _ => hn)
          (m := H - δ - K + 4 * H) ?_) hA) b hb).trans ?_)
        · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_X_pow _ _).le ha)
        · rw [← Nat.cast_add]
          exact Nat.cast_le.2 (by omega)
      rw [hsplit, ← sub_add_cancel (subfieldInProof_27 p n R (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ K *
        D p (ResidueGeometry.PrimeFieldClosure p) I Q)) P, add_mul]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := mulMemDep_2 hR connectedComponentInInProof_2
        have h2 : submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (K + e) (subfieldInProof_19 p n R F) *
            submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 ((K : ℝ) + e + ((5 * H - K : ℕ) : ℝ)) ≤
            submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_19 p n R F) *
              submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 k :=
          mulBoundInProof_86 (unfoldSubmoduleLe _ (by omega)) fun x hx => hmono (by
            have : K + e + (5 * H - K) ≤ k := by omega
            exact_mod_cast this) hx
        exact mulBoundInProof_86 le_sup_left le_rfl (h2 h1)
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_right hP) (hmono ?_ connectedComponentInInProof_2)
        have : 5 * H - K ≤ k := by omega
        exact_mod_cast this
  obtain ⟨⟨a, b, ha, hb, hab⟩, ⟨a', b', ha', hb', hab'⟩⟩ := hB (ResidueGeometry.PrimeFieldClosure p) f δ H rEqZero hf (by omega)
  have place : ∀ (w : Fin 2) (a b : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)), a.totalDegree ≤ 4 * H →
      b.totalDegree ≤ 4 * H → (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * f) + b * X w ^ (3 * H) →
      grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
        (Submodule.span (ResidueGeometry.PrimeFieldClosure p)
            {grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (inlCastSucc R w)) ^ (3 * H)} ⊔
          submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_19 p n R F) ⊔
          null p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_19 p n R F) τ (arithmeticRoth_18 γ₀ (lam * (4 * H * (1 + s))))
            (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_185 R j f)) ^
              elimInProof_48 R (n - 1) K (3 * H) t₀ j f) 1) *
          submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 k := by
    intro w a b ha hb hw
    have hE : grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) =
        subfieldInProof_27 p n R (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (a * (X 1 ^ (H - δ) * f))) +
          grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (inlCastSucc R w)) ^ (3 * H) *
            subfieldInProof_27 p n R (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) b) := by
      have e1 : grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) =
          subfieldInProof_27 p n R (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) ((X 0 * X 1) ^ (2 * H))) := by
        rw [hembImpl]
        simp only [map_pow, map_mul, rename_X]
        rfl
      have e2 : subfieldInProof_27 p n R (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X w ^ (3 * H))) =
          grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (inlCastSucc R w)) ^ (3 * H) := by
        rw [hembImpl]
        simp only [map_pow, rename_X]
      rw [e1, hw, map_add, map_add, map_mul (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p)) b, map_mul (subfieldInProof_27 p n R), e2]
      ring
    rw [hE]
    refine Submodule.add_mem _ (mulBoundInProof_86 (sup_le_sup_right le_sup_right _) le_rfl (core a ha)) ?_
    refine Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (hmono ?_ (hPMemSubmoduleDep_3 (grpOverMemSubmoduleDep_3 (fun _ => hn) hb)))
    have : 4 * H ≤ k := by omega
    exact_mod_cast this
  have hBoundedDegreeIdentity : grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
      submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 k :=
    depIffSupport.2 fun a ha => (depIffSupport_2.1 (hEqImpl 1) a ha).le.trans (by
      simp only [Pi.one_apply]
      push_cast
      nlinarith)
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hBoundedDegreeIdentity, ?_⟩, ?_⟩)
  · refine depIffSupport.2 fun a ha => (depIffSupport_2.1 (hEqImpl τ) a ha).le.trans ?_
    show ((2 * H : ℕ) : ℝ) * (τ (Sum.inl 0) + τ (Sum.inl 1)) ≤ lam * (4 * H * (1 + s))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add inlInProof_57 hτ1) (by positivity : (0 : ℝ) ≤ 2 * H)]
  · refine (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun e' => ?_⟩)
    · have h := place 0 a' b' ha' hb' hab'
      have hU : grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p)
          (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_185 R 1 (Sum.inl 0))) ^
            elimInProof_48 R (n - 1) K (3 * H) t₀ 1 (Sum.inl 0) =
          grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (inlCastSucc R 0)) ^ (3 * H) := by
        show grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p)
          (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 0))) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have h := place 1 a b ha hb hab
      have hU : grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p)
          (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_185 R 1 (Sum.inl 1))) ^
            elimInProof_48 R (n - 1) K (3 * H) t₀ 1 (Sum.inl 1) =
          grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (X (inlCastSucc R 1)) ^ (3 * H) := by
        show grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p)
          (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1))) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have hU : grpOver p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p)
          (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_185 R 1 (Sum.inr e'))) ^
            elimInProof_48 R (n - 1) K (3 * H) t₀ 1 (Sum.inr e') = 1 := pow_zero _
      have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
        (1 : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticRothCarrier R => n)) hBoundedDegreeIdentity
      rw [one_mul] at h1
      simp only [hU]
      exact mulBoundInProof_86 (le_sup_left.trans le_sup_left) le_rfl h1

end Arithmetic.Roth
