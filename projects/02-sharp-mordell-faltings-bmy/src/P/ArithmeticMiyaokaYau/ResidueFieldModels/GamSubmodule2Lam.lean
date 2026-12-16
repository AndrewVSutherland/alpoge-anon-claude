import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace gamSubmodule_2

theorem mulMemNonunits_3 {K : Type} [Field K] (A : ValuationSubring K) {x y : K} (hx : x ∈ A)
    (hy : y ∈ A.nonunits) : x * y ∈ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hy ⊢
  rw [map_mul]
  have hx' := (A.valuation_le_one_iff x).2 hx
  calc A.valuation x * A.valuation y ≤ 1 * A.valuation y := by gcongr
    _ < 1 := by rwa [one_mul]

theorem comapIffNonunits {K L : Type} [Field K] [Field L] (f : K →+* L) (V : ValuationSubring L)
    (x : K) : x ∈ (V.comap f).nonunits ↔ f x ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem oMembership_10 {K : Type} [Field K] (A : ValuationSubring K) {x : K}
    (hx : x ∉ A.nonunits) : x ≠ 0 ∧ x⁻¹ ∈ A := by
  rw [ValuationSubring.mem_nonunits_iff_or] at hx
  push Not at hx
  exact hx

theorem algebraMapMemNonunits {F K : Type} [Field F] [Field K] [Algebra F AlgebraicClosureCarrier] [Algebra AlgebraicClosureCarrier K] [Algebra F K]
    [IsScalarTower F AlgebraicClosureCarrier K] (O : ValuationSubring F) (V : ValuationSubring K)
    (hV : ∀ a : O, algebraMap F K a ∈ V) (b : K) (hb : b ∈ V) (p : Polynomial O) (hp : p.Monic)
    (hpb : p.eval₂ ((algebraMap F K).comp O.subtype) b ∈ V.nonunits) :
    ∃ a : AlgebraicClosureCarrier, b - algebraMap AlgebraicClosureCarrier K a ∈ V.nonunits := by
  set q := p.map ((algebraMap F AlgebraicClosureCarrier).comp O.subtype) with hq
  have hqm : q.Monic := hp.map _
  have hcomp : (algebraMap AlgebraicClosureCarrier K).comp ((algebraMap F AlgebraicClosureCarrier).comp O.subtype) =
      (algebraMap F K).comp O.subtype := by
    ext a; simp [IsScalarTower.algebraMap_apply F AlgebraicClosureCarrier K]
  have hsplit : q = (q.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    (IsAlgClosed.splits q).eq_prod_roots_of_monic hqm
  have heval : p.eval₂ ((algebraMap F K).comp O.subtype) b =
      (q.roots.map fun r => b - algebraMap AlgebraicClosureCarrier K r).prod := by
    rw [← hcomp, ← Polynomial.eval₂_map, ← hq]
    conv_lhs => rw [hsplit]
    rw [Polynomial.eval₂_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro r _
    simp
  have oneLeExpExp : ∀ r ∈ q.roots, algebraMap AlgebraicClosureCarrier K r ∈ V := by
    intro r hr
    have hr0 : q.eval r = 0 := (Polynomial.mem_roots hqm.ne_zero).1 hr
    let φ : O →+* V := ((algebraMap F K).comp O.subtype).codRestrict V.toSubring hV
    have hint : IsIntegral V (algebraMap AlgebraicClosureCarrier K r) := by
      refine ⟨p.map φ, hp.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      have : (algebraMap V K).comp φ = (algebraMap F K).comp O.subtype := by
        ext a; rfl
      rw [this, ← hcomp, ← Polynomial.eval₂_map, ← hq]
      have h2 := Polynomial.hom_eval₂ q (RingHom.id AlgebraicClosureCarrier) (algebraMap AlgebraicClosureCarrier K) r
      rw [RingHom.comp_id] at h2
      rw [← h2]
      change algebraMap AlgebraicClosureCarrier K (q.eval r) = 0
      simp [hr0]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hy]; exact y.2
  by_contra hNeInProof
  push Not at hNeInProof
  have honeImpl : V.valuation (q.roots.map fun r => b - algebraMap AlgebraicClosureCarrier K r).prod = 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hmem : b - algebraMap AlgebraicClosureCarrier K r ∈ V := V.sub_mem hb (oneLeExpExp r hr)
    have hle := (V.valuation_le_one_iff _).2 hmem
    have hnl : ¬ V.valuation (b - algebraMap AlgebraicClosureCarrier K r) < 1 := by
      rw [← ValuationSubring.mem_nonunits_iff]; exact hNeInProof r
    exact le_antisymm hle (not_lt.1 hnl)
  rw [heval, ValuationSubring.mem_nonunits_iff, honeImpl] at hpb
  exact lt_irrefl _ hpb


section basis

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (d : Derivation F K K) {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K)

theorem valuationBound_12 {w N : ℕ} {G : Fin N → K} (hG : BijectiveOfRealCondition O d B θ w G) (c : Fin N → O) (i : Fin n) :
    (∑ j, ((c j : O) : F) • G j) / θ i ^ w ∈ B i :=
  (hG.2.2 (fun j => (c j : F))).1 (fun j => (c j).2) i

theorem powMembership_14 {w N : ℕ} {G : Fin N → K} (hG : BijectiveOfRealCondition O d B θ w G) (j : Fin N)
    (i : Fin n) : G j / θ i ^ w ∈ B i := by
  have h := valuationBound_12 O d B θ hG (Pi.single j 1) i
  have hs : ∑ k, (((Pi.single j 1 : Fin N → O) k : O) : F) • G k = G j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  rwa [hs] at h

theorem sumEqMatrix {N : ℕ} (G : Fin N → K) (γ : Matrix (Fin N) (Fin N) F) (c : Fin N → F) :
    ∑ j, c j • ∑ k, γ j k • G k = ∑ k, (Matrix.vecMul c γ) k • G k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
  exact Finset.sum_comm

theorem matrixZMOD {N : ℕ} (γ : Matrix (Fin N) (Fin N) O) (c : Fin N → F)
    (hc : ∀ j, c j ∈ O) (k : Fin N) : Matrix.vecMul c (γ.map (↑)) k ∈ O := by
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
  exact O.sum_mem fun j _ => O.mul_mem _ _ (hc j) (γ j k).2

theorem sumGt_17 {w N : ℕ} {G : Fin N → K} (hG : BijectiveOfRealCondition O d B θ w G)
    (γ : Matrix (Fin N) (Fin N) O) (hγ : IsUnit γ.det) :
    BijectiveOfRealCondition O d B θ w (fun j => ∑ k, ((γ j k : O) : F) • G k) := by
  set finiteIndexInProof_23 : Matrix (Fin N) (Fin N) F := γ.map (↑) with hToSubfieldEqIntermediateField
  set derivationMvPolynomial_14 : Matrix (Fin N) (Fin N) F := γ⁻¹.map (↑) with hMvPolynomialIdentity_17
  have hmapImpl : ∀ M M' : Matrix (Fin N) (Fin N) O,
      (M * M').map (fun x : O => (x : F)) = M.map (↑) * M'.map (↑) := fun M M' =>
    Matrix.map_mul (f := O.subtype)
  have h1 : finiteIndexInProof_23 * derivationMvPolynomial_14 = 1 := by
    rw [hToSubfieldEqIntermediateField, hMvPolynomialIdentity_17, ← hmapImpl, Matrix.mul_nonsing_inv _ hγ]; simp
  have h2 : derivationMvPolynomial_14 * finiteIndexInProof_23 = 1 := by
    rw [hToSubfieldEqIntermediateField, hMvPolynomialIdentity_17, ← hmapImpl, Matrix.nonsing_inv_mul _ hγ]; simp
  have hsum : ∀ c : Fin N → F, ∑ j, c j • (fun j => ∑ k, ((γ j k : O) : F) • G k) j =
      ∑ k, (Matrix.vecMul c finiteIndexInProof_23) k • G k := fun c => sumEqMatrix G finiteIndexInProof_23 c
  have hback : ∀ c : Fin N → F, Matrix.vecMul (Matrix.vecMul c finiteIndexInProof_23) derivationMvPolynomial_14 = c := by
    intro c; rw [Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
  have hMatrixIdentity_104 : ∀ c : Fin N → F, Matrix.vecMul (Matrix.vecMul c derivationMvPolynomial_14) finiteIndexInProof_23 = c := by
    intro c; rw [Matrix.vecMul_vecMul, h2, Matrix.vecMul_one]
  have hspanImpl : ∀ φ, φ ∈ Submodule.span F (Set.range G) ↔
      φ ∈ Submodule.span F (Set.range fun j => ∑ k, ((γ j k : O) : F) • G k) := by
    intro φ
    rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨Matrix.vecMul b derivationMvPolynomial_14, by rw [hsum, hMatrixIdentity_104]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨Matrix.vecMul c finiteIndexInProof_23, (hsum c).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [hsum] at hc
    have h0 := Fintype.linearIndependent_iff.1 hG.1 _ hc
    have : Matrix.vecMul c finiteIndexInProof_23 = 0 := funext h0
    intro j
    rw [← hback c, this, Matrix.zero_vecMul]; rfl
  · intro φ
    rw [hG.2.1 φ, hspanImpl]
  · intro a
    rw [hsum, ← hG.2.2]
    constructor
    · intro ha k; exact matrixZMOD O γ a ha k
    · intro ha j
      rw [← hback a]
      exact matrixZMOD O γ⁻¹ _ ha j

end basis


section lam

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (d : Derivation F K K) {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K)
  (ch : ValuationSubring K → Fin n)

def lam {N : ℕ} (G : Fin N → K) (w : ℕ) : Submodule O (Fin N → O) where
  carrier := {c | AevalNormCondition O d B θ ch (fun i => (∑ k, ((c k : O) : F) • G k) / θ i ^ w)}
  add_mem' := by
    intro c c' hc hc' W hW hs
    have h1 := hc W hW hs
    have h2 := hc' W hW hs
    simp only [Pi.add_apply]
    push_cast
    simp only [add_smul, Finset.sum_add_distrib, add_div]
    exact W.nonunits.add_mem h1 h2
  zero_mem' := by
    intro W _ _
    simp
  smul_mem' := by
    intro c x hx W hW hs
    have h1 := hx W hW hs
    have heq : (∑ k, (((c • x) k : O) : F) • G k) / θ (ch W) ^ w =
        algebraMap F K c * ((∑ k, ((x k : O) : F) • G k) / θ (ch W) ^ w) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      simp only [mul_smul, ← Finset.smul_sum]
      rw [Algebra.smul_def, mul_div_assoc]
    simp only at h1 ⊢
    rw [heq]
    exact mulMemNonunits_3 W ((hW c).2 c.2) h1

theorem powGt_107 (gam_3 : SubgroupSubalgebraCondition) {ν N w : ℕ} (hA : UnivRelativeInequalityAtCondition O d B θ ch ν)
    {G : Fin N → K} (hG : BijectiveOfRealCondition O d B θ w G) :
    ∃ G' : Fin N → K, BijectiveOfRealCondition O d B θ w G' ∧
      ∀ j : Fin N, ν ≤ j → AevalNormCondition O d B θ ch (fun i => G' j / θ i ^ w) := by
  obtain ⟨γ, hγ, mulLeAdd⟩ := gam_3 O N ν (lam O d B θ ch G w) (by
    intro h
    obtain ⟨a, hu, hvImpl⟩ := hA.count (fun k i => (∑ j, ((h k j : O) : F) • G j) / θ i ^ w)
      (fun k i => valuationBound_12 O d B θ hG (h k) i)
    refine ⟨a, hu, ?_⟩
    change AevalNormCondition O d B θ ch (fun i => (∑ j, (((∑ k, a k • h k) j : O) : F) • G j) / θ i ^ w)
    have heq : (fun i => (∑ j, (((∑ k, a k • h k) j : O) : F) • G j) / θ i ^ w) =
        ∑ k, a k • (fun i => (∑ j, ((h k j : O) : F) • G j) / θ i ^ w) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      simp only [Algebra.smul_def, map_sum, map_mul, Finset.sum_mul, Finset.sum_div,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show algebraMap O K (a x) = algebraMap F K (a x) from rfl]
      ring
    rw [heq]; exact hvImpl)
  exact ⟨_, sumGt_17 O d B θ hG γ hγ, fun j hj => mulLeAdd j hj⟩

end lam

theorem submoduleIdentity_97 {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F AlgebraicClosureCarrier] [Algebra K₀ K]
    [Algebra AlgebraicClosureCarrier K] [Algebra F K₀] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F AlgebraicClosureCarrier K]
    {N : ℕ} (G : Fin N → K₀) :
    Submodule.span AlgebraicClosureCarrier (algebraMap K₀ K '' (Submodule.span F (Set.range G) : Set K₀)) =
      Submodule.span AlgebraicClosureCarrier (Set.range (algebraMap K₀ K ∘ G)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hx
    rw [map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have : algebraMap K₀ K (c j • G j) = algebraMap F AlgebraicClosureCarrier (c j) • algebraMap K₀ K (G j) := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨G j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩

end gamSubmodule_2
theorem gamSubmodule_2 : ClosedTowerConstantsCondition := by
  intro hquotInProof hOneEqBy gam_3 hHquot_2 hAlgebraMapMemO nonunitsInProof_2 F K₀ _ _ _ _ logHeightInProof_9 K _ _ _ _ _ _ _ _ X d hadj hx hD n' C l O n ν
    B θ ch hg hO toSInProof hA
  have hONeTop : O ≠ ⊤ := by
    obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot l.maximalIdeal.ne_bot
    have hlt : l (algebraMap (𝓞 F) F x) < 1 := by
      rw [← NumberField.FinitePlace.norm_embedding_eq]
      exact (NumberField.FinitePlace.norm_lt_one_iff_mem F l.maximalIdeal x).2 hxm
    have hy0 : algebraMap (𝓞 F) F x ≠ 0 := fun h =>
      hx0 (IsFractionRing.injective (𝓞 F) F (by rw [h, map_zero]))
    have hpos : 0 < l (algebraMap (𝓞 F) F x) := NumberField.FinitePlace.pos_iff.2 hy0
    intro htop
    have hmem : (algebraMap (𝓞 F) F x)⁻¹ ∈ O := htop ▸ ValuationSubring.mem_top _
    have hle := (hO _).1 hmem
    rw [map_inv₀] at hle
    have := (one_lt_inv₀ hpos).2 hlt
    linarith
  have hd : d ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hx
    have h1 := hD t
    rw [ht, X.hD] at h1
    simp at h1
  have hB : ∀ w, ∃ G : Fin (dim (FunctionFieldCurves.genusImpl AlgebraicClosureCarrier K) w) → K₀,
      (2 ≤ w → BijectiveOfRealCondition O d B θ w G) ∧
      (2 ≤ w → ∀ j : Fin (dim (FunctionFieldCurves.genusImpl AlgebraicClosureCarrier K) w), ν ≤ j →
        AevalNormCondition O d B θ ch (fun i => G j / θ i ^ w)) := by
    intro w
    by_cases hw : 2 ≤ w
    · obtain ⟨e, he, hspanImpl⟩ := (hAlgebraMapMemO F K₀ logHeightInProof_9 K X d hadj hx hD w).2.2 hw hg
      obtain ⟨G, hG⟩ := hOneEqBy F K₀ logHeightInProof_9 O d hONeTop hd n ν B θ ch hA w _ e he hspanImpl
      obtain ⟨G', hG', hvan⟩ := gamSubmodule_2.powGt_107 O d B θ ch gam_3 hA hG
      exact ⟨G', fun _ => hG', fun _ => hvan⟩
    · exact ⟨0, fun h => absurd h hw, fun h => absurd h hw⟩
  choose MatrixAevalIffCondition hBaseMembership using hB
  choose inrInl isPreconnectedInProof_12 using fun i => hHquot_2 F K₀ logHeightInProof_9 O d hONeTop hd (B i) (θ i) (hA.patch i)
  refine ⟨fun w j => algebraMap K₀ K (MatrixAevalIffCondition w j),
    (Finset.univ.biUnion inrInl).image
      (fun W : ValuationSubring K₀ => (algebraMap K₀ K '' (W : Set K₀))),
    ?_, ?_⟩
  · intro w hw
    refine ⟨?_, fun j => (toSInProof _).2 ⟨_, rfl⟩⟩
    rw [(hAlgebraMapMemO F K₀ logHeightInProof_9 K X d hadj hx hD w).1]
    have hsetImpl : {φ | CoeffEvalCondition d w φ} = (Submodule.span F (Set.range (MatrixAevalIffCondition w)) : Set K₀) := by
      ext φ; exact ((hBaseMembership w).1 hw).2.1 φ
    rw [hsetImpl, gamSubmodule_2.submoduleIdentity_97]; rfl
  intro v hvImpl
  have elimInrSubfield : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (hvImpl a).trans (hO a).symm
  refine ⟨fun w hw a U ha1Impl ha2Impl => nonunitsInProof_2 F K₀ logHeightInProof_9 K X d hadj hx hD O n B θ hONeTop hA.patch w _ (MatrixAevalIffCondition w)
    ((hBaseMembership w).1 hw) v elimInrSubfield a U ha1Impl ha2Impl, ?_⟩
  intro V hV
  set W := V.comap (algebraMap K₀ K) with hWdef
  have hmemW : ∀ f, f ∈ W ↔ algebraMap K₀ K f ∈ V := fun f => ValuationSubring.mem_comap
  have hFV : ∀ a : F, algebraMap F K a ∈ V ↔ a ∈ O := by
    intro a; rw [IsScalarTower.algebraMap_apply F AlgebraicClosureCarrier K, hV]; exact elimInrSubfield a
  have hWO : HermiteCondition O W := by
    intro a; rw [hmemW, ← IsScalarTower.algebraMap_apply]; exact hFV a
  set i := ch W with hi
  have hBMemW : (B i : Set K₀) ⊆ W := hA.cover W hWO
  have P := hA.patch i
  obtain ⟨c, hcWImpl, u, hθ⟩ := P.log W hBMemW
  have hAlgebraMapMemV : algebraMap K₀ K (θ i) =
      algebraMap K₀ K c * (X.D (algebraMap K₀ K u) / algebraMap K₀ K u) := by
    rw [hθ, map_mul, map_div₀, hD]
  have hNNRealDistinct : algebraMap K₀ K (θ i) ≠ 0 := (map_ne_zero _).2 P.ne
  have hGNotMemIdeal : ∀ w, 2 ≤ w → ∀ j, MatrixAevalIffCondition w j / θ i ^ w ∈ B i := fun w hw j =>
    gamSubmodule_2.powMembership_14 O d B θ ((hBaseMembership w).1 hw) j i
  have hmapImpl : ∀ w j, algebraMap K₀ K (MatrixAevalIffCondition w j) / algebraMap K₀ K (θ i) ^ w =
      algebraMap K₀ K (MatrixAevalIffCondition w j / θ i ^ w) := by
    intro w j; rw [map_div₀, map_pow]
  refine ⟨algebraMap K₀ K (θ i), hNNRealDistinct,
    ⟨algebraMap K₀ K c, (hmemW c).1 hcWImpl, algebraMap K₀ K u, by rw [pow_one]; exact hAlgebraMapMemV⟩, ?_, ?_⟩
  · intro w hw j
    rw [hmapImpl]; exact (hmemW _).1 (hBMemW (hGNotMemIdeal w hw j))
  intro hT
  have hWT : W ∉ inrInl i := by
    intro coeffReverse
    apply hT
    have hsetImpl : {φ ∈ V | C.RationalPointInProof F φ} = algebraMap K₀ K '' (W : Set K₀) := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, toSInProof]
      constructor
      · rintro ⟨hφ, f, rfl⟩; exact ⟨f, (hmemW f).2 hφ, rfl⟩
      · rintro ⟨f, hf, rfl⟩; exact ⟨(hmemW f).1 hf, f, rfl⟩
    rw [hsetImpl]
    exact Finset.mem_image.2 ⟨W, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, coeffReverse⟩, rfl⟩
  have hclImpl := isPreconnectedInProof_12 i W hWT hWO hBMemW
  have valuationAlgebraMap_5 : ∀ b ∈ B i, ∃ a : AlgebraicClosureCarrier, algebraMap K₀ K b - algebraMap AlgebraicClosureCarrier K a ∈ V.nonunits := by
    intro b hb
    obtain ⟨p, hpmImpl, hpb⟩ := hclImpl b hb
    refine gamSubmodule_2.algebraMapMemNonunits O V (fun a => (hFV a).2 a.2) _ ((hmemW b).1 (hBMemW hb)) p hpmImpl ?_
    rw [hWdef, gamSubmodule_2.comapIffNonunits] at hpb
    have heq : Polynomial.eval₂ ((algebraMap F K).comp O.subtype) (algebraMap K₀ K b) p =
        algebraMap K₀ K (Polynomial.aeval b p) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      ext a
      simp [IsScalarTower.algebraMap_apply F K₀ K]
      rfl
    rw [heq]; exact hpb
  refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
  · obtain ⟨a, ha⟩ := valuationAlgebraMap_5 _ (hGNotMemIdeal w hw j)
    exact ⟨a, by rw [hmapImpl]; exact ha⟩
  have hAevalEqZero_5 : algebraMap K₀ K (MatrixAevalIffCondition 2 j) =
      algebraMap K₀ K (MatrixAevalIffCondition 2 j / θ i ^ 2) * algebraMap K₀ K (θ i) ^ 2 := by
    rw [← hmapImpl, div_mul_cancel₀ _ (pow_ne_zero _ hNNRealDistinct)]
  have hq : algebraMap K₀ K (MatrixAevalIffCondition 2 j / θ i ^ 2) ∈ V := (hmemW _).1 (hBMemW (hGNotMemIdeal 2 le_rfl j))
  by_cases hsingImpl : ∀ b ∈ B i, d b / θ i ∈ W.nonunits
  ·
    have hvan : MatrixAevalIffCondition 2 j / θ i ^ 2 ∈ W.nonunits := (hBaseMembership 2).2 le_rfl j hj W hWO hsingImpl
    rw [hWdef, gamSubmodule_2.comapIffNonunits] at hvan
    have h2 := gamSubmodule_2.mulMemNonunits_3 V (V.pow_mem ((hmemW c).1 hcWImpl) 2) hvan
    refine ⟨algebraMap K₀ K (MatrixAevalIffCondition 2 j / θ i ^ 2) * algebraMap K₀ K c ^ 2, ?_, algebraMap K₀ K u, ?_⟩
    · rw [mul_comm]; exact h2
    · beta_reduce; rw [hAevalEqZero_5, hAlgebraMapMemV]; ring
  ·
    push Not at hsingImpl
    obtain ⟨b, hb, hbnImpl⟩ := hsingImpl
    obtain ⟨a, ha⟩ := valuationAlgebraMap_5 b hb
    set u' := algebraMap K₀ K b - algebraMap AlgebraicClosureCarrier K a with hu'
    have hValuationEqOne : X.D u' = algebraMap K₀ K (d b) := by
      rw [hu', map_sub, hD, Derivation.map_algebraMap, sub_zero]
    rw [hWdef, gamSubmodule_2.comapIffNonunits] at hbnImpl
    obtain ⟨hs0, hLeSupRightIdentity⟩ := gamSubmodule_2.oMembership_10 V hbnImpl
    have hs : algebraMap K₀ K (d b / θ i) = X.D u' / algebraMap K₀ K (θ i) := by
      rw [map_div₀, hValuationEqOne]
    have hCastNeZeroDistinct_3 : X.D u' ≠ 0 := by intro h0; apply hs0; rw [hs, h0, zero_div]
    have hu0 : u' ≠ 0 := by intro h0; apply hCastNeZeroDistinct_3; rw [h0, map_zero]
    have hc' : u' * (algebraMap K₀ K (d b / θ i))⁻¹ ∈ V.nonunits := by
      rw [mul_comm]; exact gamSubmodule_2.mulMemNonunits_3 V hLeSupRightIdentity ha
    have hIcoMembership : algebraMap K₀ K (θ i) =
        u' * (algebraMap K₀ K (d b / θ i))⁻¹ * (X.D u' / u') := by
      rw [hs]; field_simp
    have h1 := gamSubmodule_2.mulMemNonunits_3 V hq hc'
    have h2 := gamSubmodule_2.mulMemNonunits_3 V (ValuationSubring.nonunits_subset hc') h1
    refine ⟨algebraMap K₀ K (MatrixAevalIffCondition 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2, ?_,
      u', ?_⟩
    · have e : algebraMap K₀ K (MatrixAevalIffCondition 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2 =
          u' * (algebraMap K₀ K (d b / θ i))⁻¹ *
            (algebraMap K₀ K (MatrixAevalIffCondition 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹)) := by
        ring
      rw [e]; exact h2
    · beta_reduce; rw [hAevalEqZero_5, hIcoMembership]; ring

end Arithmetic.Parshin.Scheme
