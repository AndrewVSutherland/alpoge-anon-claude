import P.TranscendenceValuations.SmoothHypersurfaceCharts.FieldsAtlasGermToFrameData
import P.TranscendenceValuations.SmoothHypersurfaceCharts.DetEqFromCols

set_option autoImplicit false
noncomputable section
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set UniformBounds UniformBounds.CompEquivIsTranscendenceBasisTheory
open DynamicalSetting (AlgebraicClosureCarrier)

namespace ProjectiveVarieties.K.hGBound_4

theorem aevalEqRange {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {s w b J x p : Γ} {j m : ℕ} (finsuppStrictBound : 0 < w) (w1Impl : w ≤ 1) (l : j ≤ m)
    (q : s * w ^ j ≤ b * (J * x) ^ m) (h : x * p ≤ w) : s * p ^ m ≤ b * J ^ m := by
  refine le_of_mul_le_mul_right ?_ (pow_pos finsuppStrictBound m)
  calc s * p ^ m * w ^ m ≤ s * p ^ m * w ^ j := mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' w1Impl l)
    _ = s * w ^ j * p ^ m := mul_right_comm _ _ _
    _ ≤ b * (J * x) ^ m * p ^ m := mul_le_mul' q le_rfl
    _ = b * J ^ m * (x * p) ^ m := by simp only [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' h m)

variable {k Ω R L τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : κ → R} {D : κ → Derivation Ω R R}

theorem evalMemMul (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (rel : UniformBounds.MvPolynomialCardCondition) (pow : UniformBounds.NumberFieldSubfieldCondition) (diag : DerivationIsTranscendenceBasis) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    (permInProof_13 : subringInProof_4 t D₀) (submoduleZMod_10 : subringInProof_4 y D) (aMemIntermediateField : NumberFieldHeightOneSpectrum Ω R) {O : ValuationSubring R} {u : τ → Ω} {w : κ → R} {i₀ : τ}
    (hd : IsTranscendenceBasisValuation k O (Sum.elim (algebraMap Ω R ∘ u) w) (.inl i₀)) (submoduleInProof_36 : IsTranscendenceBasis k u) (mapDomainEqDegree : IsTranscendenceBasis Ω w) {n : ℕ}
    {ι : Fin (n + 1) → R →ₐ[Ω] L} (P : PadicAlgClCondition ι) {A : Type} [Fintype A] {a : A → Ω} {φ : A → Fin (n + 1) → R} {m c l : ℕ} {b : Fin l → Ω}
    {ν : submoduleInProof_69 Ω R} (good : SubringSubalgebraCondition_4 k ν t y ι m c b (∑ J, a J • ∏ i, ι i (φ J i))) {β p : Ω}
    (hβ : ht b (O.comap (algebraMap Ω R)) ≤ (O.comap (algebraMap Ω R)).valuation β) (hp : p = u i₀) :
    (∑ J, a J • ∏ i, φ J i) * algebraMap Ω R p ^ m / (algebraMap Ω R β ^ c * (algebraMap Ω R (evalInProof D₀ u) * evalInProof D w ^ (n + 1)) ^ m) ∈ O := by
  have := zeroLocusGt k Ω
  obtain ⟨AddSubgroupCondition, primeInProof⟩ := finrankIdentity vEqZero permInProof_13.fg submoduleInProof_36
  obtain ⟨arithmeticInProof_3, submoduleInProof_37⟩ := finrankIdentity vEqZero submoduleZMod_10.fg mapDomainEqDegree
  have j0Impl := (matrixMvPolynomial vEqZero permInProof_13 primeInProof).1
  have j1Impl := (matrixMvPolynomial vEqZero submoduleZMod_10 submoduleInProof_37).1
  obtain ⟨fL, -, -, tb, -⟩ := pow.2 Ω R submoduleZMod_10.fg aMemIntermediateField L _ ι P
  have fkImpl := IntermediateFieldCharZeroCondition.trans permInProof_13.fg fL
  obtain ⟨E, submoduleZMod⟩ := finrankIdentity vEqZero fL (tb κ y submoduleZMod_10.tb)
  obtain ⟨idealInProof_7, mvPolynomialLam⟩ := finrankIdentity vEqZero fkImpl (isTranscendenceBasisElim permInProof_13.tb submoduleZMod.tb)
  obtain ⟨D₁, f₁⟩ := finrankIdentity vEqZero fkImpl (isTranscendenceBasisElim submoduleInProof_36 (tb κ w mapDomainEqDegree))
  obtain ⟨d1, -⟩ := diag k Ω R τ κ u w arithmeticInProof_3 permInProof_13.fg submoduleInProof_36 submoduleInProof_37 aMemIntermediateField O i₀ hd n L ι P
  have e := oneLtLog (fun _ => AlgHom.id Ω R) a φ p β (evalInProof D₀ u) (evalInProof D w) m c
  simp only [AlgHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [← e]
  refine d1 A _ fun O' hO' => ?_
  obtain ⟨comapInProof, -, ⟨ϖ, un⟩, -, le, -⟩ := uniformBounds k L fkImpl _ O' _ _ hO'.1
  obtain ⟨x, hx, q⟩ := good idealInProof_7 mvPolynomialLam O' comapInProof ϖ un
  have hb := valuationBound_48 (algebraMap Ω L) (O' := O') (by
    ext s
    rw [← hO'.2 0]
    simp) hβ
  have b0Impl : algebraMap Ω L β ≠ 0 := O'.valuation.pos_iff.1 ((valuePos_14 _ _).trans_le hb)
  have hx1 : O'.valuation (evalInProof D₁ x * algebraMap Ω L p) ≤ O'.valuation ϖ := un.2.2 _ (hp ▸ (le D₁ f₁ x).2 hx)
  rw [(matrixMvPolynomial vEqZero mvPolynomialLam f₁).2 x, detEqFromCols rel permInProof_13 submoduleZMod mvPolynomialLam, finrankEqSubmodule submoduleZMod_10 ι submoduleZMod, map_mul, map_pow, map_mul] at q
  rw [oneLtLog, valuationIff_4 _ (mul_ne_zero (pow_ne_zero _ b0Impl) (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 j0Impl)
    (Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 j1Impl)))), map_mul, map_mul, map_pow, map_pow, map_pow]
  rw [map_mul] at hx1
  exact aevalEqRange (O'.valuation.pos_iff.2 un.1) un.2.1.le (Nat.sub_le _ _)
    (q.trans (mul_le_mul' (pow_le_pow_left' hb c) le_rfl)) hx1

omit [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [CharZero k] in
theorem comapAlgebraMap_2 {O : ValuationSubring R} {u : κ → R} {i : κ} (h : IsTranscendenceBasisValuation k O u i) (e : τ ≃ κ) : IsTranscendenceBasisValuation k O (u ∘ e) (e.symm i) :=
  ⟨h.1.comp_equiv e, by simpa using h.2.1, fun P n v => by
    classical
    rw [← MvPolynomial.aeval_rename]
    refine h.2.2 _ (fun z => n (MvPolynomial.rename_injective _ e.injective (z.trans (map_zero _).symm))) fun m => v ?_
    obtain ⟨j, a, rfl⟩ := MvPolynomial.mem_vars_rename _ _ m
    simpa using a⟩

end ProjectiveVarieties.K.hGBound_4

namespace ProjectiveVarieties.K
open hGBound_4

theorem topIdentityUniformBoundsMap : SmoothHypersurfacesProjectiveData → SubmoduleAckMembershipCondition → SubringUniformBoundsCondition → DerivationIsTranscendenceBasis → NormedAddCommGroupInnerProduct := by
  intro o topIdentity_2 dg uniformPointsSucc Ω R _ _ _ _ _ _ d r q t z D y μ fg tb isHomogeneousIdentity ge rangeLeStar factorialBoundIdentity
  classical
  have := zeroLocusGt AlgebraicClosureCarrier Ω
  obtain ⟨ν, subIsSymm, n1, n2Impl⟩ := topIdentity_2 Ω R d r q t z D y μ fg tb isHomogeneousIdentity ge rangeLeStar factorialBoundIdentity
  obtain ⟨m, m0, c, l, r', b, ψ, hψ, H⟩ := o.uniformBounds_74 Ω R _ _ t z D ν fg tb isHomogeneousIdentity ge subIsSymm
  obtain ⟨l', b', hb'⟩ := dg Ω R d r q t z D y μ fg tb isHomogeneousIdentity ge rangeLeStar factorialBoundIdentity l r' b ψ
  obtain ⟨D₀, f₀⟩ := finrankIdentity o.vEqZero fg tb
  have fkImpl := IntermediateFieldCharZeroCondition.trans fg isHomogeneousIdentity.fg
  have key : ∀ O : ValuationSubring R, ∃ γ ≠ (0 : R), ∀ (n : ℕ) (u : Fin n → R) i, IsTranscendenceBasisValuation AlgebraicClosureCarrier O u i → ¬ Over Ω O →
      ∀ s, CharZeroCondition_3 AlgebraicClosureCarrier Ω R (Fin (s + 1)) fun _ _ _ _ _ ι => ∀ a : (Fin (s + 1) → Fin r') → Ω,
        SubringSubalgebraCondition_4 AlgebraicClosureCarrier ν t z ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) →
          BoundedByJacobianPower D O (m * (s + 1)) (∑ J, a J • ∏ i, ψ (J i)) (O.valuation γ) := fun O => by
    by_cases h : (∃ (n : ℕ) (u : Fin n → R) (i : Fin n), IsTranscendenceBasisValuation AlgebraicClosureCarrier O u i) ∧ ¬ Over Ω O
    swap
    · exact ⟨1, one_ne_zero, fun n u i a b => (h ⟨⟨n, u, i, a⟩, b⟩).elim⟩
    obtain ⟨⟨n, v, i, hvImpl⟩, no⟩ := h
    obtain ⟨e⟩ := Cardinal.eq.1 ((isTranscendenceBasisElim tb isHomogeneousIdentity.tb).cardinalMk_eq hvImpl.1)
    obtain ⟨u, w, i₀, hd, hd₀, hUniformBoundsResolveLeft, mapDomainEqDegree⟩ := (o.uniformBounds_20 AlgebraicClosureCarrier Ω R fkImpl _ _ t _ O _ tb (comapAlgebraMap_2 hvImpl e)).resolve_left no
    obtain ⟨β, -, b0Impl, eβ⟩ := valuationDistinct b (O.comap (algebraMap Ω R))
    obtain ⟨AddSubgroupCondition, primeInProof⟩ := finrankIdentity o.vEqZero fg hd₀.1
    obtain ⟨arithmeticInProof_3, submoduleInProof_37⟩ := finrankIdentity o.vEqZero isHomogeneousIdentity.fg mapDomainEqDegree
    have j0Impl := (map_ne_zero (algebraMap Ω R)).2 (matrixMvPolynomial o.vEqZero f₀ primeInProof).1
    have j1Impl := (matrixMvPolynomial o.vEqZero isHomogeneousIdentity submoduleInProof_37).1
    have b1Impl := (map_ne_zero (algebraMap Ω R)).2 b0Impl
    have p0 := (map_ne_zero (algebraMap Ω R)).2 hUniformBoundsResolveLeft.1
    refine ⟨algebraMap Ω R β ^ c * algebraMap Ω R (evalInProof D₀ u) ^ m / algebraMap Ω R (u i₀) ^ m, by positivity,
      fun _ _ _ _ _ s L _ _ _ _ ι P a g => ⟨w, fun j => (o.uniformBounds AlgebraicClosureCarrier R fkImpl _ O _ _ hd).2.1 (.inr j), ?_⟩⟩
    have := evalMemMul o.vEqZero o.uniformBounds o.rel o.pow uniformPointsSucc f₀ isHomogeneousIdentity ge hd hd₀.1 mapDomainEqDegree P g eβ.ge rfl
    rw [← map_pow O.valuation, ← map_mul, ← valuationIff_4 _ (by positivity)]
    convert this using 1
    rw [mul_pow, ← pow_mul, mul_comm (s + 1)]
    field_simp
  choose γ g0Impl hγ using key
  refine ⟨m, m0, l' + r, Fin.append b' z, fun O => if ∀ i, Fin.append b' z i ∈ O then 1 else γ O, fun O => ⟨?_, fun h => ite_eq_left h⟩,
    fun s => ?_⟩
  · beta_reduce
    split_ifs
    exacts [one_ne_zero, g0Impl O]
  obtain ⟨L, _, _, ι, P⟩ := o.pow.1 Ω R isHomogeneousIdentity.fg (Fin (s + 1))
  let _ : Algebra AlgebraicClosureCarrier L := ((algebraMap Ω L).comp (algebraMap AlgebraicClosureCarrier Ω)).toAlgebra
  have : IsScalarTower AlgebraicClosureCarrier Ω L := .of_algebraMap_eq' rfl
  obtain ⟨a, good, ne⟩ := H _ L ι P
  refine ⟨_, ne, ?_, fun O n u i hd no => ?_⟩
  · have matrixValuationSubring := o.uniformBounds_4 Ω R isHomogeneousIdentity.fg _ z D isHomogeneousIdentity μ
    obtain ⟨U, hU⟩ := (matrixValuationSubring (m * (s + 1)) fun _ => 1).1
    have pr : ∀ (n : ℕ) (J : Fin (n + 1) → Fin r'), subalgebraInProof_8 D μ (m * (n + 1)) (fun _ => 1) (∏ i, ψ (J i)) := fun n => by
      have one : ∀ j, subalgebraInProof_8 D μ m (fun _ => 1) (ψ j) := fun j O comapInProof => n1 O comapInProof ▸ hψ j O comapInProof
      induction n with
      | zero => exact fun J => by simpa using one (J 0)
      | succ n ih =>
        intro J
        rw [Fin.prod_univ_castSucc, mul_add_one]
        simpa only [mul_one] using ((matrixValuationSubring _ _).2.2 _ (ih fun i => J i.castSucc)).1 _ _ _ (one (J (Fin.last _)))
    exact (hU _).1 (sum_mem fun J _ => U.smul_mem _ ((hU _).2 (pr s J)))
  beta_reduce
  split_ifs with h
  swap
  · exact hγ O n u i hd no s L ι P a good
  obtain ⟨fL, -, -, isTranscendenceBasisInProof_33, -⟩ := o.pow.2 Ω R isHomogeneousIdentity.fg ge L _ ι P
  obtain ⟨idealInProof_7, mvPolynomialLam⟩ := finrankIdentity o.vEqZero (IntermediateFieldCharZeroCondition.trans fg fL) (isTranscendenceBasisElim tb (isTranscendenceBasisInProof_33 _ z isHomogeneousIdentity.tb))
  have mem := hb' m s L ι P a idealInProof_7 mvPolynomialLam (fun O' comapInProof h1 h2 => by
    have := comapInProof.1
    obtain ⟨ϖ, ir⟩ := IsDiscreteValuationRing.exists_irreducible O'
    have un : IooCarrierCondition O' ϖ := ⟨fun e => ir.ne_zero (Subtype.ext e), (O'.valuation_lt_one_iff ϖ).1 ir.not_isUnit, fun x hx => by
      have m := (O'.valuation_lt_one_iff ⟨x, (O'.valuation_le_one_iff x).1 hx.le⟩).2 hx
      rw [ir.maximalIdeal_eq, Ideal.mem_span_singleton'] at m
      exact (O'.valuation_le_iff _ _).2 (m.imp fun _ e => congrArg Subtype.val e)⟩
    have := good idealInProof_7 mvPolynomialLam O' comapInProof ϖ un
    rw [n2Impl _ L ι O' h2, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at this
    exact this.mono (pow_le_one' (heightLogHeight le_rfl fun i => (O'.valuation_le_one_iff _).2 (h1 i)) c)) O
    (o.uniformBounds AlgebraicClosureCarrier R fkImpl _ O _ _ hd).1.2 fun i => by simpa using h (Fin.castAdd r i)
  have j1Impl : evalInProof D z = 1 := by
    rw [evalInProof, ← Matrix.det_one (n := Fin r)]
    exact congrArg _ (Matrix.ext fun a b => (isHomogeneousIdentity.dual a b).trans Matrix.one_apply.symm)
  exact ⟨z, fun i => by simpa using h (Fin.natAdd l' i), by simpa [j1Impl] using mem⟩

end ProjectiveVarieties.K
