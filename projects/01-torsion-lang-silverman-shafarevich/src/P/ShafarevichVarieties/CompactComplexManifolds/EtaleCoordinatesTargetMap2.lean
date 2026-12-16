import P.ShafarevichVarieties.CompactComplexManifolds.Regular
set_option autoImplicit false
noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.Hodge
namespace MatrixIntermediateFieldCondition_2
section
variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} {y : B}
theorem contDiffAtFderiv_3 {φ : B → B} (h : ContDiffAt ℝ ∞ φ y) : ContDiffAt ℝ ∞ (fderiv ℝ φ) y := h.fderiv_right (le_of_eq rfl)
theorem contDiffAtGtFderiv {Γ : (B →L[ℝ] B) → V →L[ℂ] V} (hΓ : ContDiff ℝ ∞ Γ) {φ ψ : B → B} {R : B → V →L[ℂ] V} (h1 : ContDiffAt ℝ ∞ φ y) (h2 : ContDiffAt ℝ ∞ ψ (φ y))
    (h3 : ContDiffAt ℝ ∞ R (φ y)) : ContDiffAt ℝ ∞ (fun y => Γ (fderiv ℝ φ y) * R (φ y) * Γ (fderiv ℝ ψ (φ y))) y :=
  ((hΓ.contDiffAt.comp y (contDiffAtFderiv_3 h1)).mul (h3.comp y h1)).mul (hΓ.contDiffAt.comp y ((contDiffAtFderiv_3 h2).comp y h1))
variable {g : B → Matrix (Fin n) (Fin n) ℂ}
theorem contDiffAtGtMatrix_2 {A : B → (Fin n → ℂ) →L[ℝ] Fin n → ℂ} (hA : ContDiffAt ℝ ∞ A y) (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) (j k : Fin n) :
    ContDiffAt ℝ ∞ (fun z => ((Matrix.of fun i j => A z (Pi.single j 1) i)ᵀ * g z * (Matrix.of fun i j => A z (Pi.single j 1) i).map (starRingEnd ℂ)) j k) y := by
  have e : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z (Pi.single j 1) i) y := fun i j => contDiffAt_pi.1 (hA.clm_apply contDiffAt_const) i
  simp only [Matrix.mul_apply, transpose_apply, Matrix.map_apply, of_apply]
  exact ContDiffAt.sum fun l _ => (ContDiffAt.sum fun i _ => (e i j).mul (hg i l)).mul (conjCLE.contDiff.contDiffAt.comp y (e l k))
theorem contDiffAtGtDet_2 (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) : ContDiffAt ℝ ∞ (fun z => (g z).det) y := by
  simp only [det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hg _ _)
theorem contDiffAtGt (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) (p : (g y).PosDef) (j k : Fin n) : ContDiffAt ℝ ∞ (fun z => (g z)⁻¹ j k) y := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((contDiffAtGtDet_2 hg).inv p.det_pos.ne').mul (contDiffAtGtDet_2 fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact hg a b
theorem contDiffAtGt_17 (c : ℂ) {X : B → V →L[ℂ] V} (h : ContDiffAt ℝ ∞ X y) : ContDiffAt ℝ ∞ (fun z => c • X z) y := h.const_smul c
theorem contDiffAtGtSum_2 {f : B → Fin n → Fin n → ℂ} (hf : ∀ j k, ContDiffAt ℝ ∞ (fun z => f z j k) y) (c : ℂ) (X : Fin n → Fin n → V →L[ℂ] V) :
    ContDiffAt ℝ ∞ (fun z => c • ∑ j, ∑ k, f z j k • X j k) y :=
  contDiffAtGt_17 c (ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => (hf j k).smul contDiffAt_const)
theorem contDiffAtGtPolynomial {T : B → V →L[ℂ] V} (h : ContDiffAt ℝ ∞ T y) (s : Finset ℕ) (c : ℕ → ℂ) (p : ℕ → Polynomial ℂ) :
    ContDiffAt ℝ ∞ (fun z => ∑ k ∈ s, c k • Polynomial.aeval (T z) (p k)) y := by
  simp only [Polynomial.aeval_eq_sum_range]
  exact ContDiffAt.sum fun k _ => contDiffAtGt_17 _ (ContDiffAt.sum fun i _ => contDiffAtGt_17 _ (h.pow i))
theorem logLeFinrank {σ : Matrix (Fin n) (Fin n) ℂ → V →L[ℂ] V} (h : ∀ y : Fin n → Fin n → ℂ, (∀ j k, ContDiffAt ℝ ∞ (fun z : Fin n → Fin n → ℂ => Matrix.of z j k) y) →
    (Matrix.of y).PosDef → ContDiffAt ℝ ∞ (fun z => σ (Matrix.of z)) y) : ContinuousOn σ {g | g.PosDef} := fun g p =>
  (h g (fun j k => contDiffAt_pi.1 (contDiffAt_pi.1 contDiffAt_id j) k) p).continuousAt.continuousWithinAt
theorem filterUpwardsIsOpenInterPreimage {M : Type} [TopologicalSpace M] (c c' : OpenPartialHomeomorph M B) {x : M} (h : x ∈ c.source) (h' : x ∈ c'.source) {P : B → Prop}
    (p : ∀ x ∈ c.source ∩ c'.source, P (c x)) : ∀ᶠ y in 𝓝 (c x), P y := by
  filter_upwards [(c.isOpen_inter_preimage_symm c'.open_source).mem_nhds ⟨c.map_source h, by simpa [c.left_inv h] using h'⟩] with y m
  exact c.right_inv m.1 ▸ p _ ⟨c.map_target m.1, m.2⟩
theorem valuationIdentity_10 {R : Type} [Monoid R] {a b X Y : R} (i : a * b = 1) (h : a * X = Y * a) : a * X * b = Y := by rw [h, mul_assoc, i, mul_one]
end

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} (G : NormedAddCommGroupNormedSpaceCond n V) {g : B → FlipCondition n} {y : B}
theorem contDiffAtGt_10 (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) (p : (g y).PosDef) :
    ContDiffAt ℝ ∞ (fun z => G.L (g z)) y ∧ ContDiffAt ℝ ∞ (fun z => G.Λ (g z)) y ∧ ContDiffAt ℝ ∞ (fun z => G.σ (g z)) y := by
  have h1 : ContDiffAt ℝ ∞ (fun z => G.L (g z)) y := contDiffAtGtSum_2 (f := fun z j k => g z j k) hg I fun j k => G.a j * G.b k
  have h2 : ContDiffAt ℝ ∞ (fun z => G.Λ (g z)) y := contDiffAtGtSum_2 (f := fun z j k => (g z)⁻¹ k j) (fun j k => contDiffAtGt hg p k j) (-I) fun j k => G.b' k * G.a' j
  have h3 : ContDiffAt ℝ ∞ (fun z => G.T (g z)) y := contDiffAt_const.add (contDiffAtGt_17 I (h1.sub h2))
  exact ⟨h1, h2, contDiffAtGtPolynomial h3 (Finset.range (n + 1)) (fun k => (-1) ^ k) fun k => Lagrange.basis (Finset.range (n + 1)) (existsIdealMvPolynomial n) k⟩
end MatrixIntermediateFieldCondition_2
open MatrixIntermediateFieldCondition_2

theorem etaleCoordinatesTargetMap : MatrixConditionSubmonoidSingleData → SubmonoidIsLocalizationCondition → SubmonoidEtaleCoordinatesCondition → SubmonoidConditionSourceCondition := by
  intro l d1 d3 n V _ _ _ G Z
  obtain ⟨c1, -, c3Impl, ofNatCond, -⟩ := d1 n Z
  obtain ⟨g1, g2, continuousLinearMapInProof, -, -, liftExistsNatGe⟩ := l.G2 n V G
  obtain ⟨-, -, -, k4, hDelIdentity, hMap, -⟩ := l.MvPolynomialIdealCondition n V G
  have i1Impl : ∀ c : EtaleCoordinates n Z.M, SourceChartAtCondition_2 c → ∀ y ∈ c.target, G.Γ (toP c y) * G.Γ (chartAtInProof c y) = 1 := fun c s y m => by rw [← g2, (c3Impl c s y m).2.1, g1]
  have i2Impl : ∀ c : EtaleCoordinates n Z.M, SourceChartAtCondition_2 c → ∀ y ∈ c.target, G.Γ (chartAtInProof c y) * G.Γ (toP c y) = 1 := fun c s y m => by rw [← g2, (c3Impl c s y m).1, g1]
  have differentiableAtEqToP : ∀ (a : Z.M → V →L[ℂ] V) (c : EtaleCoordinates n Z.M), SourceChartAtCondition_2 c → ∀ y ∈ c.target, (∃ c', SourceChartAtCondition_2 c' ∧ c.symm y ∈ c'.source ∧ ContDiffAt ℝ ∞ (G.toPChartAt a c') (c' (c.symm y))) →
      ContDiffAt ℝ ∞ (G.toPChartAt a c) y := by
    rintro a c s y m ⟨c', s', m', h⟩
    have h1 := (ofNatCond c c' s s' _ ⟨c.map_target m, m'⟩).1
    have e := filterUpwardsIsOpenInterPreimage c c' (c.map_target m) m' (P := fun y => G.toPChartAt a c y =
        G.Γ (fderiv ℝ (c' ∘ c.symm) y) * G.toPChartAt a c' ((c' ∘ c.symm) y) * G.Γ (fderiv ℝ (c ∘ c'.symm) ((c' ∘ c.symm) y))) fun x k => by
      simp only [Function.comp_apply, NormedAddCommGroupNormedSpaceCond.toPChartAt, c.left_inv k.1, c'.left_inv k.2, (ofNatCond c c' s s' x k).2.2.1, (ofNatCond c' c s' s x k.symm).2.2.2.1, g2, mul_assoc, algebraicIndependentEqZero]
    rw [c.right_inv m] at h1 e
    exact (contDiffAtGtFderiv continuousLinearMapInProof h1 (ofNatCond c' c s' s _ ⟨m', c.map_target m⟩).1 h).congr_of_eventuallyEq e
  have loc : ∀ a : Z.M → V →L[ℂ] V, (∀ c : EtaleCoordinates n Z.M, SourceChartAtCondition c → ∀ y ∈ c.target, ContDiffAt ℝ ∞ (G.toPChartAt a c) y) → SourceContDiffAtCondition_2 (G.toPChartAt a) := fun a h x =>
    ⟨_, Z.differentiableAtGtTop x, mem_chart_source _ x, eventually_of_mem (chart_target_mem_nhds _ x) (h _ (Z.differentiableAtGtTop x))⟩
  have evalIdentity_31 : ∀ (a : Z.M → V →L[ℂ] V) (F : EtaleCoordinates n Z.M → E n → V →L[ℂ] V), (∀ c, SourceChartAtCondition c → ∀ y ∈ c.target, G.toPChartAt a c y = F c y ∧ ContDiffAt ℝ ∞ (F c) y) →
      SourceContDiffAtCondition_2 (G.toPChartAt a) := fun a F h => loc a fun c s y m => (h c s y m).2.congr_of_eventuallyEq (eventually_of_mem (c.open_target.mem_nhds m) fun z k => (h c s z k).1)
  have comapInProof_2 : ∀ c : EtaleCoordinates n Z.M, SourceChartAtCondition_2 c → ∀ y ∈ c.target, G.toPChartAt (fun _ => G.h) c y = G.h := fun c s y m => valuationIdentity_10 (i1Impl c s y m) (by
    rw [hMap, mul_sub, sub_mul, (k4 (toP c y) (.id ℝ _) (.id ℝ _) rfl).1, mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
  have lamIdentityMatrix : ∀ c : EtaleCoordinates n Z.M, SourceChartAtCondition c → ∀ y ∈ c.target, G.toPChartAt (fun _ => G.N) c y = G.N := fun c s y m => valuationIdentity_10 (i1Impl c (c1 c s).1 y m) (by
    rw [hDelIdentity, mul_smul_comm, smul_mul_assoc, (k4 (toP c y) (Jm n) (Jm n) (ContinuousLinearMap.ext fun w => (((c1 c s).2 y m).1 w).symm)).1])
  have isSaturatedIff_3 := fun (c : EtaleCoordinates n Z.M) (s : SourceChartAtCondition c) y (m : y ∈ c.target) =>
    (l.subgroupInProof_6 n V G _ (Z.pos (c.symm y))).2.2.2.2.2.2.2 (toP c y) ((c1 c s).2 y m).1 (c3Impl c (c1 c s).1 y m).2.2.ne'
  have monoMvPolynomial : ∀ c : EtaleCoordinates n Z.M, SourceChartAtCondition c → ∀ y ∈ c.target, ∀ j k, ContDiffAt ℝ ∞ (fun z => pullToP Z.g c z j k) y := fun c s y m j k => by
    obtain ⟨c', θ, s', m', p⟩ := Z.contDiffAtIdentity (c.symm y)
    have h1 := (ofNatCond c c' (c1 c s).1 (c1 c' s').1 _ ⟨c.map_target m, m'⟩).1
    have e := filterUpwardsIsOpenInterPreimage c c' (c.map_target m) m' (P := fun y => pullToP Z.g c y j k = pull (fderiv ℝ (c' ∘ c.symm) y) (pullToP Z.g c' ((c' ∘ c.symm) y)) j k) fun x q => by
      rw [Function.comp_apply, c.left_inv q.1, (d3 n Z c c' x s s' q.1 q.2).2.2.2]
      rfl
    rw [c.right_inv m] at h1 e
    have h2 := ((l.E8 n V G).1 _ θ _ p).self_of_nhds.1
    exact (contDiffAtGtMatrix_2 (g := fun z => pullToP Z.g c' ((c' ∘ c.symm) z)) (contDiffAtFderiv_3 h1) (fun a b => ContDiffAt.comp (g := fun z => pullToP Z.g c' z a b) y (h2 a b) h1) j k).congr_of_eventuallyEq e
  have continuousLinearMapProj_2 : ∀ c : EtaleCoordinates n Z.M, SourceChartAtCondition c → ∀ y ∈ c.target, G.toPChartAt (fun x => G.L (Z.g x)) c y = G.L (pullToP Z.g c y) ∧ G.toPChartAt (fun x => G.Λ (Z.g x)) c y = G.Λ (pullToP Z.g c y) ∧
      G.toPChartAt (fun x => G.σ (Z.g x)) c y = G.σ (pullToP Z.g c y) := fun c s y m =>
    ⟨valuationIdentity_10 (i1Impl c (c1 c s).1 y m) (isSaturatedIff_3 c s y m).2.2.1, valuationIdentity_10 (i1Impl c (c1 c s).1 y m) (isSaturatedIff_3 c s y m).2.2.2.1, valuationIdentity_10 (i1Impl c (c1 c s).1 y m) (isSaturatedIff_3 c s y m).2.2.2.2⟩
  have hTMembership := fun (c : EtaleCoordinates n Z.M) (s : SourceChartAtCondition c) y (m : y ∈ c.target) => contDiffAtGt_10 G (g := pullToP Z.g c) (monoMvPolynomial c s y m) (isSaturatedIff_3 c s y m).1
  refine ⟨fun a h => loc a fun c s y m => differentiableAtEqToP a c (c1 c s).1 y m (h _), fun c s y m => ⟨fun a => ⟨fun h => differentiableAtEqToP a c s y m ?_, fun u => ?_, fun a' => ?_⟩,
    valuationIdentity_10 (i1Impl c s y m) ((mul_one _).trans (one_mul _).symm), comapInProof_2 c s y m, fun η => valuationIdentity_10 (i1Impl c s y m) (G.hMulIdentity_3 _ _)⟩, fun c s y m => ?_, ?_, logLeFinrank fun y h p => (contDiffAtGt_10 G h p).2.2⟩
  · obtain ⟨c', s', m', h'⟩ := h (c.symm y)
    exact ⟨c', (c1 c' s').1, m', h'.self_of_nhds⟩
  · have e : G.Γ (chartAtInProof c y) (G.Γ (toP c y) (u (c.symm y))) = u (c.symm y) := DFunLike.congr_fun (i2Impl c s y m) _
    change G.Γ (toP c y) (a (c.symm y) (u (c.symm y))) = G.Γ (toP c y) (a (c.symm y) (G.Γ (chartAtInProof c y) (G.Γ (toP c y) (u (c.symm y)))))
    rw [e]
  · simp only [NormedAddCommGroupNormedSpaceCond.toPChartAt, Pi.mul_apply, mul_assoc]
    rw [← mul_assoc (G.Γ (chartAtInProof c y)), i2Impl c s y m, one_mul]
  · have i := i1Impl c (c1 c s).1 y m
    have lin := ((c1 c s).2 y m).1
    have t := (c3Impl c (c1 c s).1 y m).1
    refine ⟨(isSaturatedIff_3 c s y m).1, monoMvPolynomial c s y m, lamIdentityMatrix c s y m, (continuousLinearMapProj_2 c s y m).1, (continuousLinearMapProj_2 c s y m).2.1, (continuousLinearMapProj_2 c s y m).2.2, fun μ => ?_, fun w => valuationIdentity_10 i ?_, fun Ω => ?_⟩
    · have := (k4 (toP c y) (μ (c.symm y)) (chartAtToP μ c y) (by rw [chartAtToP, ← ContinuousLinearMap.comp_assoc, t, ContinuousLinearMap.id_comp])).2 lin
      exact ⟨valuationIdentity_10 i this.1, valuationIdentity_10 i this.2⟩
    · have e : toP c y (chartAtEtaleCoordinates w c y) = w (c.symm y) := DFunLike.congr_fun t _
      have := (liftExistsNatGe _ lin).2.2.1 (chartAtEtaleCoordinates w c y)
      rwa [e] at this
    · change G.Γ (toP c y) (Ω (c.symm y) • G.top) = _
      rw [map_smul, (liftExistsNatGe _ lin).1, smul_smul, mul_comm]
      rfl
  · simp only [List.forall_mem_cons]
    exact ⟨evalIdentity_31 _ (fun _ _ => G.N) fun c s y m => ⟨lamIdentityMatrix c s y m, contDiffAt_const⟩, evalIdentity_31 _ (fun _ _ => G.h) fun c s y m => ⟨comapInProof_2 c (c1 c s).1 y m, contDiffAt_const⟩,
      evalIdentity_31 _ (fun c y => G.L (pullToP Z.g c y)) fun c s y m => ⟨(continuousLinearMapProj_2 c s y m).1, (hTMembership c s y m).1⟩, evalIdentity_31 _ (fun c y => G.Λ (pullToP Z.g c y)) fun c s y m => ⟨(continuousLinearMapProj_2 c s y m).2.1, (hTMembership c s y m).2.1⟩,
      evalIdentity_31 _ (fun c y => G.σ (pullToP Z.g c y)) fun c s y m => ⟨(continuousLinearMapProj_2 c s y m).2.2, (hTMembership c s y m).2.2⟩, fun _ h => absurd h List.not_mem_nil⟩
end ProjectiveVarieties.Hodge
