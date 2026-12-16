import P.PureShimuraBounds.CanonicalModels.ExistsRefl

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.idealMvPowerSeries
open PureShimura PureShimura.Dt PureShimura.GaloisActionOnPoints PureShimura.GaloisActionOnPoints.UnivMemAnalyticAtTheory Matrix Complex Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
open AutomorphicForms (adjoinEqA StarCastGtCondition)
open AutomorphicForms.P (mvPolynomialEqSum)
open MonodromyFramework.AlgImpl (canonicalHeightsMulNonneg)

section
variable {D : Dt} {K : HasDerivAtCondition D} (H : filterInProof_5) {k w r M : ℕ} {θ θ' θ₂ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {ψ ψ₂ : MatrixMvPolynomialCondition D.n ℝ → MatrixMvPolynomialCondition D.n ℝ} {J J₂ f f' : DerivationMatrixCondition D}
  {x y : MatrixMvPolynomialCondition D.n ℝ} {z z' : ℂ × MatrixMvPolynomialCondition D.n ℂ} {ξ : MatrixMvPolynomialCondition D.n ℂ} {d d₂ : numberFieldHeight D} {g e : FlipCondition D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : memPts D.n}
theorem analyticAtInProof_17 (li : CardCondition_2) (Λ : FlipCondition r ℂ) {O : ValuationSubring ℂ} {π : ℂ} (p0 : π ≠ 0) (p1 : O.valuation π < 1)
    (s : ⊤ ≤ Submodule.span ℂ {v | ∃ l, O.valuation l = O.valuation π ∧ Λ *ᵥ v = l • v}) :
    (∀ (f : _ → ℂ) a, AnalyticAt ℂ f 0 → f 0 ≠ 0 → (∀ᶠ v in 𝓝 0, f (Λ *ᵥ v) = a * f v) → ∀ᶠ v in 𝓝 0, f v = f 0) ∧
      ∀ Φ, AnalyticAt ℂ Φ 0 → (∀ᶠ v in 𝓝 0, Φ (Λ *ᵥ v) = Λ *ᵥ Φ v) → ∃ L : MatrixMvPolynomialCondition r ℂ →L[ℂ] MatrixMvPolynomialCondition r ℂ, Φ =ᶠ[𝓝 0] L := by
  obtain ⟨t, t1, t2, t3Impl⟩ := exists_linearIndependent ℂ {v | ∃ l, O.valuation l = O.valuation π ∧ Λ *ᵥ v = l • v}
  let b₀ := Module.Basis.mk t3Impl (by rwa [Subtype.range_coe, t2])
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin r) ℂ (MatrixMvPolynomialCondition r ℂ), ∀ i, b i ∈ t := ⟨b₀.reindex (b₀.indexEquiv (Pi.basisFun ℂ _)), by simp [b₀]⟩
  choose l l1 l2Impl using fun i => t1 (hb i)
  let T := b.equivFunL
  have e : ∀ v, T.symm (l * v) = Λ *ᵥ T.symm v := fun v => by
    refine (b.equivFun_symm_apply _).trans (.trans ?_ (congrArg _ (b.equivFun_symm_apply v).symm))
    simp [mulVec_sum, mulVec_smul, l2Impl, smul_smul, mul_comm]
  have z : Tendsto T (𝓝 0) (𝓝 0) := T.continuous.tendsto' _ _ (map_zero _)
  have k := fun (f : _ → ℂ) a (u : AnalyticAt ℂ f 0) (v : ∀ᶠ v in 𝓝 0, f (Λ *ᵥ v) = a * f v) => li r l (f ∘ T.symm) O π a p0 p1 l1
    (u.comp_of_eq (T.symm.analyticAt 0) (map_zero _)) (((T.symm.continuous.tendsto' _ _ (map_zero _)).eventually v).mono fun v m =>
      (congrArg f (e v)).trans m)
  refine ⟨fun f a u n v => (z.eventually ((k f a u v).1 ?_)).mono fun v m => by simpa using m, fun Φ u v => ⟨T.symm.toContinuousLinearMap ∘L
    .pi (fun i => fderiv ℂ ((fun v => T (Φ v) i) ∘ T.symm) 0) ∘L T.toContinuousLinearMap, (z.eventually (eventually_all.2 fun i =>
      (k (fun v => T (Φ v) i) (l i) (analyticAt_pi_iff.1 ((T.analyticAt _).comp u) i) (v.mono fun v m => ?_)).2 (l1 i))).mono fun v m =>
        T.eq_symm_apply.2 (funext fun i => by simpa using m i)⟩⟩
  · simpa [n] using v.self_of_nhds.symm
  · rw [m, ← T.symm_apply_apply (Φ v), ← e, T.apply_symm_apply, T.apply_symm_apply]; rfl
theorem ofRealEqOne (a : StarCastGtCondition D g) : g.map ofReal * g⁻¹.map ofReal = 1 := by rw [← comapIffValuation_2, mul_nonsing_inv g a.1.1]; simp
theorem mapProdMapMulMap {κ : Type} {j a : ℕ} {u : _ → κ → ℂ} (a0 : 0 < a) (p : TotalDegreeMatrixCondition D (fun z => σ z = z) j θ (aevalIdentity_18 D a u)) (hx : x ∈ D.X) (hy : y ∈ D.X)
    (n : u x ≠ 0) : IdealIndRenameBindData (σ ∘ θ y) (θ x) → IdealIndRenameBindData (σ ∘ u y) (u x) := fun ⟨s, _, e⟩ => by
  obtain ⟨t, P, t0, p⟩ := p
  refine neIffExistsEqSuccOfNeZero (t := t * s ^ j / σ t) a0 n fun I => ((p I).2.2 x hx).trans ?_
  have := (map_prod σ _ _).symm.trans ((congrArg σ ((p I).2.2 y hy)).trans ((map_mul _ _ _).trans
    (congrArg _ (MvPolynomial.map_eval (σ : ℂ →+* ℂ) _ _))))
  rw [show MvPolynomial.map _ (P I) = P I from MvPolynomial.ext _ _ fun m => (MvPolynomial.coeff_map _ _ m).trans ((p I).2.1 m)] at this
  erw [this, e, ← hom (p I).1, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero σ).2 t0)]
  rfl
theorem idealAevalIdentity {κ : Type} {a : ℕ} {u u' : _ → κ → ℂ} (j : K.idealInProof_4 d k u u') : K.idealInProof_4 d (k * a) (aevalIdentity_18 D a u) (aevalIdentity_18 D a u') := fun I => by
  simpa [aevalIdentity_18] using mvPolynomialGt_16 K d j (MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun l _ => MvPolynomial.isHomogeneous_X ℂ (I l))
include H
theorem ackGt {κ : Type} {j : ℕ} {u : _ → κ → ℂ} (h : K.idealInProof_4 d k θ θ') (e : ∀ᶠ y in 𝓝[D.X] d.y', ψ y ∈ D.X ∧ θ' y = J y • θ (ψ y))
    (p : TotalDegreeMatrixCondition D (fun z => d.σ z = z) j θ u) : ∃ t : ℂ, t ≠ 0 ∧ K.idealInProof_4 d (k * j) u fun y i => t * J y ^ j * u (ψ y) i := by
  obtain ⟨t, P, t0, p⟩ := p
  refine ⟨d.σ t / t, div_ne_zero ((map_ne_zero _).2 t0) t0, fun i => ((fIff H (EqOfNhdsWithinFgIffTheory.eventuallyMemNhdsWithinMono H.matrixIdentityEqToP (EqOfNhdsWithinFgIffTheory.mapSubMapOne H.matrixIdentityEqToP (mvPolynomialGt_16 K d h (p i).1) t)
    (fun x m => ((p i).2.2 x m).symm) fun _ _ => rfl)).2.2 _).2 (e.mono fun y m => ?_)⟩
  rw [show MvPolynomial.map _ (P i) = P i from MvPolynomial.ext _ _ fun m => (MvPolynomial.coeff_map _ _ m).trans ((p i).2.1 m)]
  simp only [Pi.smul_apply, smul_eq_mul, m.2, (p i).2.2 _ m.1]
  erw [← hom (p i).1]
  field_simp
theorem statement_eq_proof_type (a : d₂.σ = d.σ) (b : d₂.y = d.y) (c : d₂.y' = d.y') (e : d₂.h = d.h) (j : K.J d₂ k f f') : K.J d k f ((d₂.s / d.s) ^ k • f') := by
  obtain ⟨u, u1, primrecGtUnpair, wittVector, u4, hNLeT_2, hSupportEqSumLeCardNsmul⟩ := (H.matrixIdentityEqToP D K d).2.2.2.2.2.1 _ (div_ne_zero d₂.ok.2.2.2.1 d.ok.2.2.2.1)
  rw [mul_div_cancel₀ _ d.ok.2.2.2.1] at hNLeT_2
  obtain rfl : d₂ = u := by cases d₂; cases u; simp_all
  exact (hSupportEqSumLeCardNsmul _ _ _).1 j
theorem sNeIdeal {a : ℕ} {t : ℂ} (a0 : 0 < a) (t0 : t ≠ 0) (j : K.idealInProof_4 d k θ θ') (u : K.idealInProof_4 d (k * a) (aevalIdentity_18 D a θ) fun y I => t * aevalIdentity_18 D a θ y I)
    (h : ∀ i, AnalyticAtCondition_2 D (θ · i) d.y') (n : θ d.y' ≠ 0) : ∃ s : ℂ, s ≠ 0 ∧ K.idealInProof_4 d k θ fun y => s • θ y := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have c := fun f o => ((H.it D f).2.1 _ d.ok.2.1 o).1.tendsto
  have v := ((eventually_all.2 fun I => ((fIff H (idealAevalIdentity j I)).2.2 _).1 (u I)).and ((c _ (h i)).eventually_ne n)).mono fun y m =>
    And.intro m (show (θ' y i / θ y i) ^ a = t by simpa [aevalIdentity_18, div_pow, div_eq_iff (pow_ne_zero a m.2)] using m.1 fun _ => i)
  have z : ∀ {y}, (θ' y i / θ y i) ^ a = t → θ' y i / θ y i ≠ 0 := fun e o => t0 (by rw [← e, o, zero_pow a0.ne'])
  refine ⟨_, z (v.self_of_nhdsWithin d.ok.2.1).2, fun l => ((fIff H (j l)).2.2 _).2 ((v.and (pNeNatDegree a0 ((c _ (fIff H (j i)).2.1).div (c _ (h i)) n)
    (v.mono fun _ m => m.2))).mono fun y m => ?_)⟩
  obtain ⟨s, -, e⟩ := neIffExistsEqSuccOfNeZero a0 (fun o => z m.1.2 (by rw [o]; simp)) m.1.1.1
  simp only [← m.2, Pi.div_apply, e, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ m.1.1.2]
theorem idealInProof_27 (d : numberFieldHeight D) (K : HasDerivAtCondition D) (a : StarCastGtCondition D g) (hy : y ∈ D.X) (h : AnalyticAtCondition_2 D f (g *ᵥ y)) : AnalyticAtCondition_2 D (idealInProof D g k f) y :=
  let ⟨_, _, e, _, _, j⟩ := existsReflOfReal (K := K) H d a hy; e ▸ (fIff H (j k f h)).1
theorem IsOpenIsConnectedCondition.valuationStrictBound (l : IsOpenIsConnectedCondition K k θ θ' ψ J x) (d : numberFieldHeight D) (a : StarCastGtCondition D g) : ∃ J', IsOpenIsConnectedCondition K k (fun y i => idealInProof D g k (θ · i) y) θ' (g⁻¹ *ᵥ ψ ·) J' x ∧
    ∀ᶠ y in 𝓝[D.X] x, ∀ w f, inrGtEqMatrix w ψ J f y = inrGtEqMatrix w (g⁻¹ *ᵥ ψ ·) J' (idealInProof D g w f) y := by
  have b := ((H.cn D).2.1 g a).1
  have m := b.2 _ l.zModIff
  have e : ∀ᶠ y in 𝓝[D.X] x, ∀ w f, inrGtEqMatrix w ψ J f y = inrGtEqMatrix w (g⁻¹ *ᵥ ψ ·) (inrGtEqMatrix 1 ψ J (idealInProof D g⁻¹ 1 1)) (idealInProof D g w f) y := l.e.mono fun y u w f => by
    rw [inrGtEqMatrix, ← GaloisActionOnPoints.K.subMemIdeal H.cn (k := w) (f := f) u.1, ← mul_nonsing_inv g a.1.1, ← GaloisActionOnPoints.K.idealIdentity_13 H.cn g b u.1]
    simp only [inrGtEqMatrix, idealInProof, Pi.one_apply]
    ring
  refine ⟨_, ⟨l.m, l.differentiableAtGtTop (idealInProof_27 H d K b l.zModIff ⟨1, analyticAt_const, .of_forall fun _ => rfl⟩), fun i => ?_, (l.e.and e).mono fun y u =>
    ⟨b.2 _ u.1.1, funext fun i => (congrFun u.1.2 i).trans (u.2 k (θ · i))⟩, mul_ne_zero (pow_ne_zero _ l.n)
      (one_div_ne_zero (pow_ne_zero _ (GaloisActionOnPoints.K.castGtDistinct H.cn b l.zModIff).1))⟩, e⟩
  convert l.differentiableAtGtTop (w := 0) (idealInProof_27 (k := 0) (f := (K.cd · i)) H d K b l.zModIff ((analyticAtIff_2 K m).2 ((analyticAt_pi_iff.1 analyticAt_id i).congr
    (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ m).1) fun v o => (congrFun (K.bij.1 v o).2 i).symm)))) using 2
  simp [inrGtEqMatrix, idealInProof]
theorem uEqToLex (K : HasDerivAtCondition D) {α} (hx : x ∈ D.X) (n : subringInProof_13 D x α) : ∃ g β, StarCastGtCondition D g ∧ StarCastGtCondition D β ∧ g *ᵥ D.y₀ = x ∧ β *ᵥ D.y₀ = D.y₀ ∧ matrixInProof_4 α * g = g * β ∧
    (∀ u a, AnalyticAtCondition_2 D u D.y₀ → u D.y₀ ≠ 0 → (∀ᶠ y in 𝓝[D.X] D.y₀, u (β *ᵥ y) = a * u y) → ∀ᶠ y in 𝓝[D.X] D.y₀, u y = u D.y₀) ∧
    ∀ φ : _ → MatrixMvPolynomialCondition D.n ℝ, (∀ i, AnalyticAtCondition_2 D (fun y => K.cd (φ y) i) D.y₀) → (∀ᶠ y in 𝓝[D.X] D.y₀, φ y ∈ D.X ∧ φ (β *ᵥ y) = β *ᵥ φ y) →
      ∃ L : MatrixMvPolynomialCondition K.N ℂ →L[ℂ] MatrixMvPolynomialCondition K.N ℂ, ∀ᶠ y in 𝓝[D.X] D.y₀, K.cd (φ y) = L (K.cd y) := by
  obtain ⟨v, -, e, -⟩ := ((H.gp D).2.2.2.2 _ mvPolynomialEqSum).2.2.1 x hx
  obtain ⟨g, a, rfl⟩ : ∃ g, StarCastGtCondition D g ∧ x = g *ᵥ D.y₀ := ⟨_, L.expMembership_2 D v, e⟩
  obtain ⟨q, -, f, O, π, p0, p1, s⟩ := n
  have m : ∀ {g h}, StarCastGtCondition D g → StarCastGtCondition D h → StarCastGtCondition D (g * h) := fun u v =>
    ⟨⟨by rw [det_mul]; exact u.1.1.mul v.1.1, L.MvPolynomialIsHomogeneousCondition.mul u.1.2 v.1.2⟩, fun y o => by rw [← mulVec_mulVec]; exact u.2 _ (v.2 y o)⟩
  have b := m ((H.cn D).2.1 g a).1 (m (GaloisActionOnPoints.K.comapIdentity_6 q.1) a)
  have b1Impl : (g⁻¹ * (matrixInProof_4 α * g)) *ᵥ D.y₀ = D.y₀ := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, show matrixInProof_4 α *ᵥ _ = _ from f, mulVec_mulVec, nonsing_inv_mul g a.1.1, one_mulVec]
  have b2Impl : g⁻¹ * (matrixInProof_4 α * g) * g⁻¹ = g⁻¹ * matrixInProof_4 α := by rw [← mul_assoc, mul_nonsing_inv_cancel_right _ _ a.1.1]
  refine ⟨g, _, a, b, rfl, b1Impl, (mul_nonsing_inv_cancel_left _ _ a.1.1).symm, ?_⟩
  generalize g⁻¹ * (matrixInProof_4 α * g) = β at *
  have b3Impl := (L.comapIdentityEqOfReal β _).symm.trans (congrArg comapIdentity b1Impl)
  have c : ∀ y ∈ D.X, K.cd (β *ᵥ y) = (K.A * β.map ofReal * K.B) *ᵥ K.cd y := fun y o => by
    rw [← coeffGtEqV K (K.cd _), (K.bij.2 _ (b.2 y o)).2.2, IntegralExpansions.isAlgebraicInProof_150.mvPolynomialIdentity_37 (ofRealInProof_4 b.1).2 (ofRealEqOne b) b3Impl (L.comapIdentityEqOfReal β y).symm, ← mulVec_mulVec,
      ← mulVec_mulVec, (K.bij.2 y o).2.2]; rfl
  have z : K.cd D.y₀ = 0 := K.op.2.2.2.1 (((K.bij.2 _ mvPolynomialEqSum).2.2.trans coeffEqZero).trans (mulVec_zero _).symm)
  have z' : K.pt 0 = D.y₀ := z ▸ (K.bij.2 _ mvPolynomialEqSum).2.1
  have o : ∀ᶠ v in 𝓝 0, K.cd (K.pt v) = v ∧ K.pt ((K.A * β.map ofReal * K.B) *ᵥ v) = β *ᵥ K.pt v :=
    mem_of_superset (K.op.1.mem_nhds (z ▸ (K.bij.2 _ mvPolynomialEqSum).1)) fun v o => let ⟨p, q⟩ := K.bij.1 v o
      ⟨q, (congrArg K.pt ((c _ p).trans (congrArg _ q)).symm).trans (K.bij.2 _ (b.2 _ p)).2.1⟩
  obtain ⟨l1, l2Impl⟩ := analyticAtInProof_17 H.li (K.A * β.map ofReal * K.B) p0 p1 fun w _ => by
    have := (s.trans (iSup₂_le fun l u v o => (Submodule.mem_comap (f := (K.A * g⁻¹.map ofReal).mulVecLin)).2 (Submodule.subset_span
      (s := {v | ∃ l, O.valuation l = O.valuation π ∧ (K.A * β.map ofReal * K.B) *ᵥ v = l • v}) ⟨l, u, by
        rw [mulVecLin_apply, ← mulVec_smul, ← show idealEqFinrank D α *ᵥ v = _ from Module.End.mem_eigenspace_iff.1 o, mulVec_mulVec, mulVec_mulVec,
          Matrix.mul_assoc _ K.B, ← Matrix.mul_assoc K.B, K.differentiableOnIdentity.2, Matrix.mul_assoc, ← mul_assoc, (IntegralExpansions.isAlgebraicInProof_150.mulIdentity_423 (ofRealInProof_4 b.1).2 b3Impl).1, ← K.differentiableOnIdentity.2,
          mul_assoc, ← comapIffValuation_2, b2Impl, comapIffValuation_2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, K.differentiableOnIdentity.1, Matrix.one_mul, idealEqFinrank]⟩)))
      ⟨g.map ofReal *ᵥ K.B *ᵥ w, rfl⟩
    rwa [Submodule.mem_comap, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec _ (D.pm _), ← (IntegralExpansions.isAlgebraicInProof_150.mulIdentity_423 (ofRealInProof_4 a.1).2 (L.comapIdentityEqOfReal g _).symm).1,
      ← mulVec_mulVec _ _ (D.pm _), mulVecMulVecCoeffGtEq, mulVec_mulVec, Matrix.mul_assoc _ _ (g.map ofReal), mul_eq_one_comm.1 (ofRealEqOne a), Matrix.mul_one, mulVec_mulVec, K.differentiableOnIdentity.1,
      one_mulVec] at this
  simp only [Ab.iffMinpolyRootSet K.toMatrixIsOpenConvexIsConnectedData mvPolynomialEqSum, analyticAtIff_2 K mvPolynomialEqSum, z]
  refine ⟨fun u t p n q => z' ▸ l1 _ t p (z'.symm ▸ n :) ((q.and o).mono fun v m => (congrArg u m.2.2).trans m.1), fun φ p q =>
    (l2Impl _ (analyticAt_pi_iff.2 p) ((q.and o).mono fun v m => ?_)).imp fun L u => (u.and o).mono fun v m => m.2.1.symm ▸ m.1⟩
  rw [m.2.2, m.1.2, c _ m.1.1]
theorem mulVecMulVecMulNonsingInv (c2 : AnalyticAtIsLinearMapCondition) : SubringAevalIffCondition := fun D α u a c hc n h n0 e => by
  obtain ⟨K⟩ := c2 D
  obtain ⟨g, β, p, q, rfl, -, s, l, -⟩ := uEqToLex H K hc n
  have b := ((H.cn D).2.1 g p).1
  have i : ∀ v, g *ᵥ g⁻¹ *ᵥ v = v := fun v => by rw [mulVec_mulVec, mul_nonsing_inv g p.1.1, one_mulVec]
  have t := tendstoInProof_3 b hc
  rw [mulVec_mulVec, nonsing_inv_mul g p.1.1, one_mulVec] at t
  simpa [idealInProof, i] using t.eventually (l (idealInProof D g 0 u) a (idealInProof_27 H ⟨.refl ℂ, _, _, 1, 1, hc, hc, ⟨by simp, by simp⟩, one_ne_zero, by
    simpa using MonodromyFramework.AlgImpl.mulIdentity_73 (AutomorphicForms.P.mvPolynomialEqAeval hc)⟩ K p mvPolynomialEqSum h) (by simpa [idealInProof] using n0) (((tendstoInProof_3 p mvPolynomialEqSum).eventually e).mono fun y m => by
      simpa [idealInProof, ← s] using (congrArg u (mulVec_mulVec y (matrixInProof_4 α) g)).symm.trans m))
end

end PureShimuraBounds.CanonicalModels.idealMvPowerSeries
