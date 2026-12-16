module

public import P.EffectiveVojtaInequality.RestrictionOfScalars.ArithmeticCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace GenInverseMulCancelTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField

section Gen
variable {K : Type} [Field K]

theorem toLinearMapLeN {σ₀ : Type} (ψ : MvPolynomial σ₀ K →ₐ[K] MvPolynomial σ₀ K)
    (M N : Submodule K (MvPolynomial σ₀ K))
    (h : ∀ P ∈ M, ∀ a ∈ P.support, ψ (monomial a 1) ∈ N) : M.map ψ.toLinearMap ≤ N := by
  rintro _ ⟨P, hP, rfl⟩
  rw [AlgHom.toLinearMap_apply, P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have e : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact N.smul_mem _ (h P hP a ha)

theorem qMemDep_12 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : idealMvPowerSeries K dep}
    (h : Q ∈ submoduleDep_2 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun b hb => (depIffSupport_2.1 h b hb).le.trans hγ

theorem qMemDep_5 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : idealMvPowerSeries K dep}
    (h : Q ∈ submoduleDep p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun b hb => (depIffSupport.1 h b hb).trans hγ

theorem unfoldSubmoduleLe (p : ℕ) [Fact p.Prime] {ν κ : Type} (n : ℕ) {k k' : ℕ} (hk : k ≤ k')
    (r : Pt p κ (idealMvPowerSeries K fun _ : ν => n)) : submoduleInProof_15 p K n k r ≤ submoduleInProof_15 p K n k' r := by
  unfold submoduleInProof_15
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => qMemDep_5 hQ ?_)
  exact_mod_cast hk

end Gen

theorem kLeBlockSize (k : ℕ) : k ≤ blockSize k := (Nat.le_self_pow two_ne_zero k).trans (powLeBlockSize k)

section inverseInProof_5
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem coeffIdentity_386 {d : ℕ} {ι : Type} (l : ι) (m : ℕ) (δ : WittVector p K)
    (w : Fin d → Fin d → WittVector p K) (Nf : MvPolynomial (Fin d) ℤ)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a = map (Int.castRingHom _) Nf) :
    (∏ i : Fin d, ∑ a : Fin d, C (((δ * w i a).coeff 0) ^ p ^ m) * X (l, a) : MvPolynomial (ι × Fin d) K) =
      C ((δ.coeff 0 ^ p ^ m) ^ d) * rename (fun a => (l, a)) (map (Int.castRingHom K) Nf) := by
  have hφ : ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K))).comp
      (Int.castRingHom (WittVector p K)) = Int.castRingHom K := RingHom.ext_int _ _
  have h2 : map (Int.castRingHom K) Nf =
      map ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K)))
        (∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a) := by
    rw [hN, map_map, hφ]
  have hcc : ∀ x : WittVector p K, WittVector.constantCoeff (p := p) (R := K) x = x.coeff 0 := fun _ => rfl
  rw [h2]
  simp only [map_prod, map_sum, map_mul, map_C, map_X, rename_C, rename_X, RingHom.coe_comp,
    Function.comp_apply, iterateFrobenius_def, hcc, WittVector.mul_coeff_zero, mul_pow]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, map_pow]

end inverseInProof_5

theorem inverseMemSubmodule (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (n : ℕ) (θ : 𝓞 F) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (z : ι → 𝓞 F) (u : ℕ → ι) (σ : Fin d → (𝓞 F →+* (WittVector p (ResidueGeometry.PrimeFieldClosure p)))) (inverseInProof_4 : PrimeCharPCondition_112)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf) (j e : ℕ) :
    (wittVectorAevalIdentity_2 p (ResidueGeometry.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ)))) ((∏ i, grpOver p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (X (u j, i))) ^ e) ∈
      Submodule.span (ResidueGeometry.PrimeFieldClosure p) {grpOver p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_367 co Nf z u j)) ^ e} := by
  have hB' : ∀ i : Fin d, (wittVectorAevalIdentity_2 p (ResidueGeometry.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ)))) (grpOver p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (X (u j, i))) =
      grpOver p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (∑ a : Fin d, C (((Ring.inverse (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) * σ i (θ ^ (a : ℕ))).coeff 0) ^ p ^ (n - 1)) *
        X (u j, a)) := fun i => inverseInProof_4 p (ResidueGeometry.PrimeFieldClosure p) ι d n _ (u j, i)
  have hA : (wittVectorAevalIdentity_2 p (ResidueGeometry.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ)))) (∏ i, grpOver p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (X (u j, i))) =
      (((Ring.inverse (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p)))).coeff 0 ^ p ^ (n - 1)) ^ d) •
        grpOver p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (rename (fun a => (u j, a)) (map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) Nf)) := by
    rw [map_prod, Finset.prod_congr rfl fun i _ => hB' i, ← map_prod (grpOver p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p)),
      coeffIdentity_386 p (u j) (n - 1) _ (fun i a => σ i (θ ^ (a : ℕ))) Nf hN, ← smul_eq_C_mul, map_smul]
  obtain ⟨E, hE, hE2Impl⟩ : ∃ E : ℤ, mvPolynomialInProof_367 co Nf z u j = C E * rename (fun a => (u j, a)) Nf ∧ E * E = 1 :=
    ⟨_, rfl, by split_ifs <;> norm_num⟩
  have hU : grpOver p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_367 co Nf z u j)) =
      (E : (ResidueGeometry.PrimeFieldClosure p)) • grpOver p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (rename (fun a => (u j, a)) (map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) Nf)) := by
    rw [hE, map_mul, map_C, map_rename, Int.coe_castRingHom, ← smul_eq_C_mul, map_smul]
  have hMap_3 : (E : (ResidueGeometry.PrimeFieldClosure p)) * (E : (ResidueGeometry.PrimeFieldClosure p)) = 1 := by rw [← Int.cast_mul, hE2Impl, Int.cast_one]
  rw [map_pow, hA, hU, smul_pow, smul_pow]
  refine Submodule.mem_span_singleton.2 ⟨(((Ring.inverse (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p)))).coeff 0 ^ p ^ (n - 1)) ^ d) ^ e * (E : (ResidueGeometry.PrimeFieldClosure p)) ^ e, ?_⟩
  rw [smul_smul, mul_assoc, ← mul_pow, hMap_3, one_pow, mul_one]

theorem wittVectorIdentity (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} (θ : 𝓞 F) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (σ : 𝓞 F →+* (WittVector p (ResidueGeometry.PrimeFieldClosure p))) (integerInProof_22 : ¬ (p : ℤ) ∣ Δ)
    (hcoImpl : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)) (x : 𝓞 F) :
    ∑ a : Fin d, WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) (ResidueGeometry.PrimeFieldClosure p)) (Ring.inverse (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) * σ (θ ^ (a : ℕ))) *
      ((co x a : ℤ) : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) = σ x := by
  have hmapImpl : ∀ w : (WittVector p (ResidueGeometry.PrimeFieldClosure p)), WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) (ResidueGeometry.PrimeFieldClosure p)) w = w := fun w =>
    WittVector.ext fun i => by rw [WittVector.map_coeff]; rfl
  have hu : IsUnit (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    have h0 : (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p))).coeff 0 = (Δ : (ResidueGeometry.PrimeFieldClosure p)) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := (ResidueGeometry.PrimeFieldClosure p))) Δ
    rw [h0]
    intro h
    exact integerInProof_22 ((CharP.intCast_eq_zero_iff (ResidueGeometry.PrimeFieldClosure p) p Δ).1 h)
  simp only [hmapImpl]
  calc ∑ a : Fin d, Ring.inverse (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) * σ (θ ^ (a : ℕ)) * ((co x a : ℤ) : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) =
        Ring.inverse (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) * σ ((Δ : 𝓞 F) * x) := by
        rw [hcoImpl x, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_zsmul, zsmul_eq_mul]
        ring
    _ = σ x := by rw [map_mul, map_intCast, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

end GenInverseMulCancelTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField

theorem inlInr_74 : PrimeConditionCondition_17 := by
  intro lKCondition hVolumeBound inverseInProof_4 reflInProof_12 inlInr_149 inlInr inlInr_151 inlInr_153 F _ _ d ι κ _ _ _ n s k θ f Δ co Nf ρ' z ρ u g τ γ p _ σ hθ inlInr_152 _hn hEvalEqNorm hρ hrel integerInProof_22 hσ hvan G hG
  have hN := inlInr_153 F d θ f Δ co Nf p σ hθ hEvalEqNorm hσ
  have hvImpl : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι × Fin d => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (fun q : ι × Fin d => co (z q.1) q.2)) ((wittVectorAevalIdentity_2 p (ResidueGeometry.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ)))) G) = 0 := by
    refine hvan _ (reflInProof_12 p (ResidueGeometry.PrimeFieldClosure p) (ι × Fin d) (κ × Fin d) (κ × Fin d) Unit n k (blockSize k) s (wittVectorAevalIdentity_2 p (ResidueGeometry.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ)))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => aevalIdentity p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (aevalIdentity p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ' i))
      (fun q => τ q.1) (fun q => τ q.1 + arithmeticInProof_66 k) γ (fun j => γ j + arithmeticInProof_66 k * k)
      (fun j _ => (∏ i, grpOver p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (X (u j, i))) ^ g j)
      (fun j _ => grpOver p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_367 co Nf z u j)) ^ g j)
      ?_ ?_ ?_ ?_ (Submodule.mem_map_of_mem hG))
    · refine GenInverseMulCancelTheory.toLinearMapLeN _ _ _ fun P hP a ha => ?_
      have hd := lKCondition p (ResidueGeometry.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a
      refine GenInverseMulCancelTheory.qMemDep_12 hd ?_
      have h1 : asIdealEqP p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k := depIffSupport.1 hP a ha
      exact h1.trans (by exact_mod_cast GenInverseMulCancelTheory.kLeBlockSize k)
    · intro j _
      refine GenInverseMulCancelTheory.toLinearMapLeN _ _ _ fun P hP a ha => ?_
      have hP1 : asIdealEqP p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k :=
        depIffSupport.1 (Submodule.mem_inf.1 hP).1 a ha
      have hP2 : asIdealEqP p (fun q : ι × Fin d => τ q.1) a ≤ γ j := depIffSupport.1 (Submodule.mem_inf.1 hP).2 a ha
      have hd1Impl := GenInverseMulCancelTheory.qMemDep_12 (lKCondition p (ResidueGeometry.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a) hP1
      have hd2Impl := GenInverseMulCancelTheory.qMemDep_12 (lKCondition p (ResidueGeometry.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ))) τ a) hP2
      have hδ : (0 : ℝ) ≤ arithmeticInProof_66 k := by unfold arithmeticInProof_66; positivity
      have h3 := inlInr_149 p (ResidueGeometry.PrimeFieldClosure p) (ι × Fin d) n k (fun q => τ q.1) (arithmeticInProof_66 k) (γ j) hδ (Submodule.mem_inf.2 ⟨hd1Impl, hd2Impl⟩)
      exact Submodule.mem_inf.2 ⟨GenInverseMulCancelTheory.qMemDep_5 hd1Impl (by exact_mod_cast GenInverseMulCancelTheory.kLeBlockSize k), h3⟩
    · exact (inlInr p (ResidueGeometry.PrimeFieldClosure p) (ι × Fin d) κ d n k (wittVectorAevalIdentity_2 p (ResidueGeometry.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ)))) (fun q b => Ring.inverse (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) ^ (k + 1) * σ q (θ ^ (b : ℕ))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => aevalIdentity p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (aevalIdentity p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ' i))
        (inlInr_151 F d ι κ n k θ f Δ co ρ' ρ p σ hθ integerInProof_22 hρ hrel)).trans
        (GenInverseMulCancelTheory.unfoldSubmoduleLe p n (GenInverseMulCancelTheory.kLeBlockSize k) _)
    · intro j _ _
      exact GenInverseMulCancelTheory.inverseMemSubmodule p n θ Δ co Nf z u σ inverseInProof_4 hN j (g j)
  have hE := hVolumeBound p (ResidueGeometry.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ))) (ResidueGeometry.PrimeFieldClosure p) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (fun q : ι × Fin d => co (z q.1) q.2))
  have hptImpl : (fun q : ι × Fin d => ∑ a : Fin d, WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) (ResidueGeometry.PrimeFieldClosure p)) ((fun q a => Ring.inverse (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ))) q.2 a) *
      wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (fun q : ι × Fin d => co (z q.1) q.2) (q.1, a)) = fun q => σ q.2 (z q.1) :=
    funext fun q => GenInverseMulCancelTheory.wittVectorIdentity p θ Δ co (σ q.2) integerInProof_22 hθ.coord (z q.1)
  have key : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι × Fin d => n) (fun q : ι × Fin d => σ q.2 (z q.1)) =
      (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι × Fin d => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (fun q : ι × Fin d => co (z q.1) q.2))).comp (wittVectorAevalIdentity_2 p (ResidueGeometry.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResidueGeometry.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ)))) :=
    (congrArg (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι × Fin d => n)) hptImpl.symm).trans hE.symm
  exact (DFunLike.congr_fun key G).trans (by rw [AlgHom.comp_apply]; exact hvImpl)

end Arithmetic
