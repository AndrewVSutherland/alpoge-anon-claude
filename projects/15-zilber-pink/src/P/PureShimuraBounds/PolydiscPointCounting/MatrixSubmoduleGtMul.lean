import P.SiegelModularVarieties.UniformizingMaps.Submodule

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.subringInProof_4
open PureShimura PureShimura.L Matrix Complex
open PureShimura.MonodromyFramework (arithmeticEqMvPolynomial)
variable {D : Dt} {N m e e' : ℕ} {s : mvPolynomialInProof_2 N} {ι κ : Type}

theorem FiniteDimensionalStarCondition.valuationStrictBound [Fintype κ] {A : (Fin N → ℂ) → Matrix ι κ ℂ} {x : (Fin N → ℂ) → κ → ℂ} (a : FiniteDimensionalStarCondition s m e A) (b : ∀ i, submoduleResidueField s m e' (x · i))
    (l : m ≤ 3) (c : Fintype.card κ ≤ s.b) (i : ι) : submoduleResidueField s m (e + e' + 2) fun v => (A v *ᵥ x v) i :=
  .mprInProof _ l (c.trans (submoduleResidueField.toLinearMapToAddMonoidHom _)) fun k => (a i k).mul (b k)
theorem FiniteDimensionalStarCondition.coeffEqF {M : Matrix ι κ ℂ} (l : m ≤ 3) (h : ∀ i j, ‖M i j‖ ≤ s.b) : FiniteDimensionalStarCondition s m 0 fun _ => M :=
  .const l fun i j => by rw [pow_zero, pow_one]; exact h i j
section
variable (hn : Fintype.card (Fin D.n) ≤ s.b) (hc : ∀ i j k, ‖(D.L.c i j k : ℂ)‖ ≤ s.b) (l : m ≤ 3) {x : (Fin N → ℂ) → MatrixMvPolynomialCondition D.n ℂ}
include hn hc l
theorem continuousInProof_18 (a : ∀ i, submoduleResidueField s m e (x · i)) : FiniteDimensionalStarCondition s m (e + 2) fun v => ad D.L ℂ (x v) := fun j k =>
  (submoduleResidueField.mprInProof Finset.univ l (hn.trans (submoduleResidueField.toLinearMapToAddMonoidHom _)) fun i => (a i).mul (FiniteDimensionalStarCondition.coeffEqF (M := (D.L.c i).map Int.cast) l (hc i) j k)).congr
    fun v _ => Matrix.sum_apply _ _ _ _
theorem continuousInProof_5 (a : ∀ i, submoduleResidueField s m e (x · i)) : FiniteDimensionalStarCondition s m (3 * e + 14) (fun v => D.e2 (x v)) ∧ FiniteDimensionalStarCondition s m (3 * e + 14) fun v => D.e2 (-x v) := by
  have h : ∀ x : (Fin N → ℂ) → MatrixMvPolynomialCondition D.n ℂ, (∀ i, submoduleResidueField s m (e + 1) (x · i)) → FiniteDimensionalStarCondition s m (3 * e + 14) fun v => D.e2 (x v) := fun x a =>
    ((((FiniteDimensionalStarCondition.ackMembership l).add (continuousInProof_18 hn hc l a)).add (((continuousInProof_18 hn hc l a).mul (continuousInProof_18 hn hc l a) l hn).smImpl (c := 2⁻¹) (by norm_num))).mono le_rfl
      (by omega)).congr fun v _ => by rw [Dt.e2, sq]
  exact ⟨h _ fun i => (a i).mono le_rfl e.le_succ, h _ fun i => ((a i).smImpl (c := -1) (by norm_num)).congr fun v _ => (neg_one_mul _).symm⟩
theorem addGt_130 : FiniteDimensionalStarCondition s m 3 (fun _ => isKillingDistinct D.L ℂ) ∧ FiniteDimensionalStarCondition s m (s.b + 6) fun _ => (isKillingDistinct D.L ℂ)⁻¹ := by
  have a : FiniteDimensionalStarCondition s m 3 fun _ => isKillingDistinct D.L ℂ := fun i j => (submoduleResidueField.mprInProof Finset.univ l (hn.trans (submoduleResidueField.toLinearMapToAddMonoidHom _)) fun r =>
    (FiniteDimensionalStarCondition.coeffEqF (M := (D.L.c i).map Int.cast) l (hc i)).mul (FiniteDimensionalStarCondition.coeffEqF (M := (D.L.c j).map Int.cast) l (hc j)) l hn r r).congr
      fun v _ => by simp [isKillingDistinct, trace, Matrix.mul_apply]
  refine ⟨a, (((a.countableLeIntermediateField l hn).smImpl (c := (isKillingDistinct D.L ℂ).det⁻¹) ?_).mono le_rfl (by omega)).congr fun _ _ => by rw [Matrix.inv_def, Ring.inverse_eq_inv']⟩
  have d : (isKillingDistinct D.L ℂ).det = ((isKillingDistinct D.L ℤ).det : ℂ) := (Int.cast_det _).symm
  have n := detNeZero (R := ℂ) D.mem
  rw [d] at n ⊢
  rw [norm_inv, norm_intCast]
  exact (inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 n))).trans one_le_two
theorem addGt_119 {σ τ : (Fin N → ℂ) → IntermediateFieldBaseSubmoduleSum D (Fin N)} (a : FiniteDimensionalStarCondition s m e σ) (b : FiniteDimensionalStarCondition s m e τ) :
    FiniteDimensionalStarCondition s m (2 * e + 4) (fun v => R (σ v) (τ v)) ∧ FiniteDimensionalStarCondition s m (2 * e + 4) fun v => R' (σ v) (τ v) := by
  have u : FiniteDimensionalStarCondition s m (2 * e + 4) fun v => evalGtIdentity (σ v) (τ v) := fun i p =>
    ((continuousInProof_18 hn hc l (x := fun v => (τ v)ᵀ p.1) fun i => b i p.1).valuationStrictBound (x := fun v => (σ v)ᵀ p.2) (fun i => a i p.2) l hn i).mono le_rfl
      (by omega)
  exact ⟨((a.detNeZero_2 b).mono le_rfl (by omega)).detNeZero_2 u, (((b.smImpl (by norm_num)).detNeZero_2 (a.smImpl (by norm_num))).mono le_rfl (by omega)).detNeZero_2
    fun i p => u i p.swap⟩
end

theorem matrixSubmoduleGtMul (K : GaloisActionOnPoints.HasDerivAtCondition D) {s : mvPolynomialInProof_2 K.N} {t : Fin K.N → (Fin K.N → ℂ) → ℂ} {ε Ψ : FlipCondition D.n ℂ} (hLe_110 : 16 ≤ s.b) (n : D.n ≤ s.b)
    (n' : K.N ≤ s.b) (hc : ∀ i j k, ‖(D.L.c i j k : ℂ)‖ ≤ s.b) (hA : ∀ i p, ‖K.A p i‖ ≤ s.b ∧ ‖K.B i p‖ ≤ s.b)
    (he : ∀ i j, ‖ε i j‖ ≤ s.b ∧ ‖Ψ i j‖ ≤ s.b) (co : ∀ p, submoduleResidueField s 3 0 (· p)) (ht : ∀ b, submoduleResidueField s 3 2 (t b))
    (hd : submoduleResidueField s 3 (4 * s.b) fun v => (arithmeticEqMvPolynomial t v).det⁻¹) : FiniteDimensionalStarCondition s 2 3 (arithmeticEqMvPolynomial t) ∧ FiniteDimensionalStarCondition s 0 (300 * s.b) (SubringSubtypeCondition K t ε) ∧ FiniteDimensionalStarCondition s 0 (300 * s.b) (matrixSubmodule_10 K t ε Ψ) ∧
      (∀ r, FiniteDimensionalStarCondition s 0 (300 * s.b) fun v => submoduleInProof K t ε Ψ v r) ∧ FiniteDimensionalStarCondition s 0 (300 * s.b) fun v => (SubringSubtypeCondition K t ε v)ᵀ * isKillingDistinct D.L ℂ * SubringSubtypeCondition K t ε v := by
  have hn : Fintype.card (Fin D.n) ≤ s.b := (Fintype.card_fin _).trans_le n
  have hN : Fintype.card (Fin K.N) ≤ s.b := (Fintype.card_fin _).trans_le n'
  have l : 1 ≤ 3 := by omega
  have analyticAtInProof : 0 ≤ 3 := by omega
  obtain ⟨k, k'⟩ := addGt_130 hn hc l
  have p : FiniteDimensionalStarCondition s 1 (2 * s.b) fun _ => epImpl K := (k'.mul (FiniteDimensionalStarCondition.coeffEqF (M := K.Aᵀ) l fun i j => (hA i j).1) l hn).mono le_rfl (by omega)
  have B := FiniteDimensionalStarCondition.coeffEqF (M := K.B) l fun i j => (hA i j).2
  have E := FiniteDimensionalStarCondition.coeffEqF (M := ε) l fun i j => (he i j).1
  have j : FiniteDimensionalStarCondition s 2 3 (arithmeticEqMvPolynomial t) := fun b q => (ht b).aevalEqPolynomial q
  have j1Impl := j.mono one_le_two le_rfl
  have j' : FiniteDimensionalStarCondition s 1 (6 * s.b) fun v => (arithmeticEqMvPolynomial t v)⁻¹ := fun a b => (((hd.mono l le_rfl).mul (j1Impl.countableLeIntermediateField l hN a b)).mono le_rfl
    (by omega)).congr fun v _ => by simp only [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  have c : ∀ q, submoduleResidueField s 1 (7 * s.b) fun v => ((2 : ℂ) • comapIffValuation K t v) q := fun q => (((submoduleResidueField.mprInProof Finset.univ l (hN.trans (submoduleResidueField.toLinearMapToAddMonoidHom _))
    fun i => j.aevalEqPolynomial j' l n' i i q).smImpl (c := 2) (by norm_num)).mono le_rfl (by omega)).congr
      fun v _ => by rw [Pi.smul_apply, smul_eq_mul, comapIffValuation, Finset.sum_apply]
  obtain ⟨h1, h2⟩ := continuousInProof_5 hn hc l (x := etaleLam K t) (p.valuationStrictBound c l hN)
  obtain ⟨h3, h4⟩ := continuousInProof_5 hn hc l (x := fun v => K.B *ᵥ v) (B.valuationStrictBound (fun q => (co q).mono l le_rfl) l hN)
  have g : FiniteDimensionalStarCondition s 1 (37 * s.b) (inrLeValuation K t) := (h3.mul h1 l hn).mono le_rfl (by omega)
  have g' : FiniteDimensionalStarCondition s 1 (37 * s.b) (etaleLamMvPolynomial_2 K t) := (h2.mul h4 l hn).mono le_rfl (by omega)
  obtain ⟨r, r'⟩ := addGt_119 hn hc l (e := 44 * s.b) ((g.mul (p.mul j1Impl.algebraicIndependentEqZero l hN) l hn).mono le_rfl (by omega))
    ((g.mul (B.mul j' l hN) l hn).mono le_rfl (by omega))
  have G : FiniteDimensionalStarCondition s 1 (2 * (44 * s.b) + 4) (SubringSubtypeCondition K t ε) := r.detNeZero_2 (E.mono le_rfl (by omega))
  have G' : FiniteDimensionalStarCondition s 0 (164 * s.b) (matrixSubmodule_10 K t ε Ψ) := fun i => i.rec (((r'.algebraicIndependentEqZero.mul k l hn).mul ((g.mul (FiniteDimensionalStarCondition.coeffEqF (M := Ψ) l
    fun i j => (he i j).2) l hn).mul g' l hn) l hn).mono zero_le_one (by omega)) (E.mono zero_le_one (by omega))
  exact ⟨j, G.mono zero_le_one (by omega), G'.mono le_rfl (by omega), fun q => (G'.mul (G.aevalEqPolynomial (j'.mono zero_le_one le_rfl) analyticAtInProof n' q)
    analyticAtInProof hn).mono le_rfl (by omega), ((G.algebraicIndependentEqZero.mul k l hn).mul G l hn).mono zero_le_one (by omega)⟩

end PureShimuraBounds.PolydiscPointCounting.subringInProof_4
