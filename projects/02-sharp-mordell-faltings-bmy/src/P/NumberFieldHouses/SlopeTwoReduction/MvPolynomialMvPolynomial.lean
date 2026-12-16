import P.NumberFieldHouses.HouseAndTraceBounds.HouseDegree

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial

section Linear
variable {R : Type} [CommRing R] {σ : Type} [DecidableEq σ]

private theorem coeffIdentity_187 (f g : MvPolynomial σ R) (j : σ) :
    (f * g).coeff (Finsupp.single j 1) =
      f.coeff 0 * g.coeff (Finsupp.single j 1) + f.coeff (Finsupp.single j 1) * g.coeff 0 := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
  simp

private theorem tEqFinsupp {μ : σ →₀ ℕ} (h : μ.degree = 1) :
    ∃ j, μ = Finsupp.single j 1 := by
  by_cases h0 : μ = 0
  · subst h0
    simp at h
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h0
  refine ⟨j, ?_⟩
  have hle : Finsupp.single j 1 ≤ μ := by
    rw [Finsupp.single_le_iff]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    omega
  have e : μ = Finsupp.single j 1 + (μ - Finsupp.single j 1) := (add_tsub_cancel_of_le hle).symm
  have hd := congrArg Finsupp.degree e
  rw [map_add, Finsupp.degree_single, h] at hd
  have h2 : (μ - Finsupp.single j 1).degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff] at h2
  rw [e, h2, add_zero]

end Linear

section Gradient
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private theorem coeffEqAeval_4 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    (mvPolynomialInProof_25 s P).coeff 0 = aeval s P := by
  have h : (constantCoeff : MvPolynomial (Fin r) (𝓞 F) →+* 𝓞 F).toIntAlgHom.comp
      (aeval fun i => C (s i) + X i) = aeval s :=
    MvPolynomial.algHom_ext fun i => by simp
  exact DFunLike.congr_fun h P

private def evalLeUniv (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : Fin r → 𝓞 F :=
  fun j => (mvPolynomialInProof_25 s P).coeff (Finsupp.single j 1)

private theorem valueEqZero_373 (s : Fin r → 𝓞 F) : evalLeUniv s 0 = 0 := by
  funext j
  simp [evalLeUniv, mvPolynomialInProof_25]

private theorem addIdentity_285 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    evalLeUniv s (P + Q) = evalLeUniv s P + evalLeUniv s Q := by
  funext j
  simp [evalLeUniv, mvPolynomialInProof_25]

private theorem subIdentity_100 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    evalLeUniv s (P - Q) = evalLeUniv s P - evalLeUniv s Q := by
  funext j
  simp [evalLeUniv, mvPolynomialInProof_25]

private theorem mulEqAeval_5 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    evalLeUniv s (P * Q) = aeval s P • evalLeUniv s Q + aeval s Q • evalLeUniv s P := by
  funext j
  have hP := coeffEqAeval_4 s P
  have hQ := coeffEqAeval_4 s Q
  simp only [mvPolynomialInProof_25] at hP hQ
  simp only [evalLeUniv, mvPolynomialInProof_25, map_mul, coeffIdentity_187, hP, hQ, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

private theorem singleIdentity_67 (s : Fin r → 𝓞 F) (i : Fin r) : evalLeUniv s (X i) = Pi.single i 1 := by
  funext j
  simp [evalLeUniv, mvPolynomialInProof_25, coeff_X', coeff_C, Pi.single_apply, Finsupp.single_left_inj, eq_comm]

private def submoduleInProof_587 (s : Fin r → 𝓞 F) : Submodule (𝓞 F) (Fin r → 𝓞 F) :=
  Submodule.span (𝓞 F) (evalLeUniv s '' (evalEqZero_4 s : Set (MvPolynomial (Fin r) ℤ)))

private theorem submoduleIdentity_222 (s : Fin r → 𝓞 F) {P Q : MvPolynomial (Fin r) ℤ} (h : aeval s P = aeval s Q) :
    (Submodule.Quotient.mk (evalLeUniv s P) : (Fin r → 𝓞 F) ⧸ submoduleInProof_587 s) = Submodule.Quotient.mk (evalLeUniv s Q) := by
  rw [Submodule.Quotient.eq, ← subIdentity_100]
  refine Submodule.subset_span ⟨P - Q, ?_, rfl⟩
  change P - Q ∈ RingHom.ker _
  rw [RingHom.mem_ker]
  simp [h]

private def derivationSubmodule_5 (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) :
    Derivation ℤ (𝓞 F) ((Fin r → 𝓞 F) ⧸ submoduleInProof_587 s) :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun a => Submodule.Quotient.mk (evalLeUniv s (Function.surjInv hs a))
      map_zero' := by
        rw [submoduleIdentity_222 s ((Function.surjInv_eq hs 0).trans (map_zero (aeval s)).symm), valueEqZero_373]
        rfl
      map_add' := fun a b => by
        rw [← Submodule.Quotient.mk_add, ← addIdentity_285]
        refine submoduleIdentity_222 s ?_
        rw [map_add]
        exact (Function.surjInv_eq hs _).trans
          (congrArg₂ (· + ·) (Function.surjInv_eq hs a) (Function.surjInv_eq hs b)).symm })
    fun a b => by
      simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
      have ha : aeval s (Function.surjInv hs a) = a := Function.surjInv_eq hs a
      have hb : aeval s (Function.surjInv hs b) = b := Function.surjInv_eq hs b
      rw [submoduleIdentity_222 s (Q := Function.surjInv hs a * Function.surjInv hs b)
        (by rw [map_mul, ha, hb]; exact Function.surjInv_eq hs _), mulEqAeval_5, ha, hb]

private theorem derivationSubmoduleEqSubmodule (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) (i : Fin r) :
    derivationSubmodule_5 s hs (s i) = Submodule.Quotient.mk (Pi.single i 1) := by
  rw [← singleIdentity_67]
  exact submoduleIdentity_222 s ((Function.surjInv_eq hs (s i)).trans (aeval_X s i).symm)

private theorem vIdentity_82 (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) {v : Fin r → 𝓞 F}
    (hvImpl : v ∈ submoduleInProof_587 s) : ∃ P ∈ evalEqZero_4 s, evalLeUniv s P = v := by
  induction hvImpl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    exact ⟨P, hP, rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, valueEqZero_373 s⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, Ideal.add_mem _ hP hQ, addIdentity_285 s P Q⟩
  | smul c x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ'⟩ := hs c
    have hQ : aeval s Q = c := hQ'
    refine ⟨Q * P, Ideal.mul_mem_left _ _ hP, ?_⟩
    have hP0 : aeval s P = 0 := RingHom.mem_ker.1 hP
    rw [mulEqAeval_5, hQ, hP0, zero_smul, add_zero]

private theorem mvPolynomialMvPolynomial_5 (s : Fin r → 𝓞 F) {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ evalEqZero_4 s)
    (δ : 𝓞 F) (i : Fin r) (h : evalLeUniv s P = δ • Pi.single i 1) :
    DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) := by
  intro μ hμ
  rcases Nat.lt_or_ge μ.degree 1 with h0 | h1
  · obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
    rw [coeffEqAeval_4, RingHom.mem_ker.1 hP]
    simp
  · obtain ⟨j, rfl⟩ := tEqFinsupp (show μ.degree = 1 by omega)
    have hj := congrFun h j
    simp only [evalLeUniv, Pi.smul_apply, smul_eq_mul] at hj
    rw [hj, coeff_C_mul, coeff_X']
    simp [Pi.single_apply, Finsupp.single_left_inj, eq_comm]

end Gradient

theorem mvPolynomialMvPolynomial_3 : ArithmeticAllDegreesFormCondition_83 := by
  intro hK hJImpl F _ _ m δ x hδ r s hs
  have matrixInProof_954 : ∀ i, ∃ P, DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) := by
    intro i
    have hkill : Submodule.Quotient.mk (δ • Pi.single i 1) = (0 : (Fin r → 𝓞 F) ⧸ submoduleInProof_587 s) := by
      rw [Submodule.Quotient.mk_smul, ← derivationSubmoduleEqSubmodule s hs i,
        ← Derivation.liftKaehlerDifferential_comp_D, ← LinearMap.map_smul, hK F δ (s i) hδ, map_zero]
    obtain ⟨P, hP, hg⟩ := vIdentity_82 s hs ((Submodule.Quotient.mk_eq_zero _).1 hkill)
    exact ⟨P, mvPolynomialMvPolynomial_5 s hP δ i hg⟩
  obtain ⟨P, hP⟩ := hJImpl F r m s δ hs matrixInProof_954 (C x)
  refine ⟨P, fun μ hμ => ?_⟩
  have h := hP μ hμ
  rw [← map_mul] at h
  exact h

end Arithmetic.AllDegreesForm
