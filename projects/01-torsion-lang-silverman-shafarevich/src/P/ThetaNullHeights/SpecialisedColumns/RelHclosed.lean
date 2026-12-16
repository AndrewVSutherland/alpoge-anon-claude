module
public import P.ThetaNullHeights.SpecialisedColumns.Pderiv

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.CharZeroRelCondition

open MvPolynomial Module Fintype

theorem monicEqZero_16 {κ σ K : Type} [Field K] [CharZero K] (z : κ → K) (t : σ → κ)
    (hind : AlgebraicIndependent ℚ (z ∘ t)) (k : κ) (hk : IsIntegral (EffectiveAlgebra.subalgebraInProof_16 (z ∘ t)) (z k)) :
    ∃ G : Polynomial (MvPolynomial σ ℚ), G.Monic ∧
      aeval z ((G.map (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom).eval (X k)) = 0 := by
  obtain ⟨p, hpmImpl, hp⟩ := hk
  have hmem : ∀ g, aeval (z ∘ t) g ∈ EffectiveAlgebra.subalgebraInProof_16 (z ∘ t) := fun g => by
    rw [EffectiveAlgebra.subalgebraInProof_16, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨g, rfl⟩
  let ackBound_4 : MvPolynomial σ ℚ →ₐ[ℚ] EffectiveAlgebra.subalgebraInProof_16 (z ∘ t) := (aeval (z ∘ t)).codRestrict _ hmem
  have hsurj : Function.Surjective ackBound_4 := by
    rintro ⟨c, hc⟩
    rw [EffectiveAlgebra.subalgebraInProof_16, Algebra.adjoin_range_eq_range_aeval] at hc
    obtain ⟨g, rfl⟩ := hc
    exact ⟨g, rfl⟩
  have hinj : Function.Injective ackBound_4 := fun a b h =>
    (algebraicIndependent_iff_injective_aeval.mp hind) (congrArg Subtype.val h)
  obtain ⟨G, rfl⟩ := Polynomial.map_surjective ackBound_4.toRingHom hsurj p
  refine ⟨G, Polynomial.monic_of_injective hinj hpmImpl, ?_⟩
  have key : (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom.comp
      (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom =
      (algebraMap (EffectiveAlgebra.subalgebraInProof_16 (z ∘ t)) K).comp ackBound_4.toRingHom := by
    refine RingHom.ext fun g => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
    rfl
  have h1 := evalIdentity_280 (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom
    (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom G (X k)
  have h2 : (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom (X k) = z k := by simp
  have h3 : ((G.map ackBound_4.toRingHom).map (algebraMap (EffectiveAlgebra.subalgebraInProof_16 (z ∘ t)) K)).eval (z k) = 0 := by
    rw [Polynomial.eval_map]; exact hp
  rw [key, ← Polynomial.map_map, h2, h3] at h1
  exact h1

theorem mvPolynomialEqCastRingHom {κ : Type} (p : MvPolynomial κ ℤ) :
    aeval (R := ℤ) (X : κ → MvPolynomial κ ℚ) p = map (Int.castRingHom ℚ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p i hp => simp [hp]

theorem relHclosed (hA : CharZeroIdealCondition_9) (hB : SubmoduleCardCondition_15) (hC : MvPolynomialPrimeCondition_10) :
    CharZeroRelCondition := by
  intro K κ μ σ _ _ _ _ _ z t rel q f hind hint hclosed hkerImpl hq hle hf hcomap
  classical
  haveI := hq
  set φ : MvPolynomial κ ℚ →+* q.ResidueField := algebraMap _ _ with hDerivativeIdentity_4
  have hφ : ∀ x, φ x = 0 ↔ x ∈ q := fun x => Ideal.algebraMap_residueField_eq_zero
  haveI : CharZero q.ResidueField := charZero_of_injective_ringHom (φ.comp C).injective
  have hInjectiveIdentity_19 : Function.Injective t := hind.injective.of_comp
  obtain ⟨π, hAlgebraMapEqIsPrime, hπ⟩ := hA K κ σ z t q f hind hint hclosed hq hle hf hcomap
  obtain ⟨j0Impl, hj0⟩ := hC σ f hf
  set r : μ → κ → q.ResidueField := fun i j => φ (pderiv j (map (Int.castRingHom ℚ) (rel i))) with hr
  let S : Submodule q.ResidueField (κ → q.ResidueField) :=
    { carrier := {v | ∀ i, ∑ j, r i j * v j = 0}
      add_mem' := fun {a b} ha hb i => by
        simp only [Set.mem_setOf_eq] at ha hb
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha i, hb i, add_zero]
      zero_mem' := fun i => by simp
      smul_mem' := fun c a ha i => by
        simp only [Set.mem_setOf_eq] at ha
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, ha i, mul_zero] }
  have hspanImpl : Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ≤ q := by
    rw [← hkerImpl]; exact hle
  have hkill : ∀ v ∈ S, ∀ a ∈ RingHom.ker (aeval (R := ℚ) z), pderivInProof_4 φ v a = 0 := by
    intro v hvImpl a ha
    rw [hkerImpl] at ha
    refine pderivEqZero_13 φ v hφ _ ?_ hspanImpl ha
    rintro _ ⟨i, rfl⟩
    exact hvImpl i
  have aevalIdentityBound_7 : ∀ a ∈ q, ∃ c, ∀ v ∈ S, pderivInProof_4 φ v a = c * pderivInProof_4 φ v π := by
    intro a ha
    obtain ⟨s, hs, b, hsbImpl⟩ := hπ a ha
    have hs0 : φ s ≠ 0 := fun h => hs ((hφ s).1 h)
    refine ⟨φ b / φ s, fun v hvImpl => ?_⟩
    have h0 := hkill v hvImpl _ hsbImpl
    rw [pderivIdentity_17, pderivIdentity_16, pderivIdentity_16, (hφ a).2 ha, (hφ π).2 hAlgebraMapEqIsPrime] at h0
    field_simp
    linear_combination h0
  have hfq : rename t f ∈ q := by
    have : f ∈ q.comap (rename t) := hcomap ▸ Ideal.mem_span_singleton_self f
    exact this
  obtain ⟨c, hc⟩ := aevalIdentityBound_7 _ hfq
  let Ψ : (κ → q.ResidueField) →ₗ[q.ResidueField] (Option σ → q.ResidueField) :=
    { toFun := fun v o => o.elim (pderivInProof_4 φ v π) (fun j => v (t j))
      map_add' := fun a b => by
        funext o; cases o <;> simp [pderivInProof_4, mul_add, Finset.sum_add_distrib]
      map_smul' := fun x a => by
        funext o; cases o <;> simp [pderivInProof_4, Finset.mul_sum, mul_left_comm] }
  let ℓ : (Option σ → q.ResidueField) →ₗ[q.ResidueField] q.ResidueField :=
    { toFun := fun w => ∑ j, φ (rename t (pderiv j f)) * w (some j) - c * w none
      map_add' := fun a b => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun x a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by ring
        · ring }
  have himgImpl : ∀ v ∈ S, ℓ (Ψ v) = 0 := by
    intro v hvImpl
    show ∑ j, φ (rename t (pderiv j f)) * v (t j) - c * pderivInProof_4 φ v π = 0
    rw [← pderivEqRename, hc v hvImpl, sub_self]
  have hinj : ∀ v ∈ S, Ψ v = 0 → v = 0 := by
    intro v hvImpl h0
    have hValueNeZero : pderivInProof_4 φ v π = 0 := congr_fun h0 none
    have ht0Impl : ∀ j, v (t j) = 0 := fun j => congr_fun h0 (some j)
    have hq0Impl : ∀ a ∈ q, pderivInProof_4 φ v a = 0 := fun a ha => by
      obtain ⟨c', hc'⟩ := aevalIdentityBound_7 a ha
      rw [hc' v hvImpl, hValueNeZero, mul_zero]
    have hAevalIdentity_4 : ∀ g, pderivInProof_4 φ v (rename t g) = 0 := fun g => by
      rw [pderivEqRename]; simp [ht0Impl]
    funext k
    obtain ⟨G, monicInProof_33, mvPolynomialEval_42⟩ := monicEqZero_16 z t hind k (hint k)
    set ρ := (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom with hρ
    have hGLeMul_2 : (G.map (φ.comp ρ)).eval (φ (X k)) = 0 := by
      rw [← evalIdentity_280]; exact (hφ _).2 (hle (RingHom.mem_ker.2 mvPolynomialEval_42))
    obtain ⟨H, hH0, expInProof_149⟩ := coeffEqOne_2 (φ.comp ρ) (φ (X k)) G (monicInProof_33.map _).ne_zero hGLeMul_2
    have hd := pderivEqDerivative φ v ρ (fun g => hAevalIdentity_4 g) (X k) H
    have hmemq : (H.map ρ).eval (X k) ∈ q := (hφ _).1 (by rw [evalIdentity_280]; exact hH0)
    have hNeInProof : φ ((H.map ρ).derivative.eval (X k)) ≠ 0 := by
      rw [Polynomial.derivative_map, evalIdentity_280]; exact expInProof_149
    rw [hq0Impl _ hmemq, pderivIdentity_13] at hd
    exact (mul_eq_zero.1 hd.symm).resolve_left hNeInProof
  have hdim : finrank q.ResidueField S ≤ card σ := by
    let domRestrictInProof := Ψ.domRestrict S
    have hInjectiveEqBy_8 : Function.Injective domRestrictInProof := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      exact Subtype.ext (hinj w.1 w.2 hw)
    have hrange : LinearMap.range domRestrictInProof ≤ LinearMap.ker ℓ := by
      rintro _ ⟨w, rfl⟩
      exact himgImpl w.1 w.2
    have hlt : LinearMap.ker ℓ ≠ ⊤ := by
      intro h
      have hmem : (Pi.single (some j0Impl) 1 : Option σ → q.ResidueField) ∈ LinearMap.ker ℓ := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hmem
      have hvalImpl : ℓ (Pi.single (some j0Impl) 1) = φ (rename t (pderiv j0Impl f)) := by
        show ∑ j, φ (rename t (pderiv j f)) * (Pi.single (some j0Impl) 1 : Option σ → q.ResidueField) (some j) -
          c * (Pi.single (some j0Impl) 1 : Option σ → q.ResidueField) none = _
        rw [Finset.sum_eq_single j0Impl (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
        simp
      rw [hvalImpl, hφ] at hmem
      apply hj0
      have : pderiv j0Impl f ∈ q.comap (rename t) := hmem
      rw [hcomap, Ideal.mem_span_singleton] at this
      exact this
    have h1 := LinearMap.finrank_range_of_inj hInjectiveEqBy_8
    have h2 := Submodule.finrank_mono hrange
    have h3 := Submodule.finrank_lt hlt
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option] at h3
    omega
  obtain ⟨B, e, hcard, hdetImpl⟩ := hB q.ResidueField κ μ r (card σ) S
    (Fintype.card_le_of_injective t hInjectiveIdentity_19) (fun v hvImpl => hvImpl) hdim
  refine ⟨B, e, hcard, fun hmem => hdetImpl ?_⟩
  have h := (hφ _).2 hmem
  rw [RingHom.map_det] at h
  refine Eq.trans ?_ h
  congr 1
  ext i j
  simp only [r, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, pderiv_map]
  congr 1
  exact (mvPolynomialEqCastRingHom _).symm

end Arithmetic.AbelianHeights.ThetaNullHeight.CharZeroRelCondition
