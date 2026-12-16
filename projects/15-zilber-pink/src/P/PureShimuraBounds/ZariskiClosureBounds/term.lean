import P.PureShimuraBounds.ZariskiClosureBounds.IntermediateFieldCountableCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SubgroupEquivSubCondition
open PureShimura PureShimura.BinaryPolynomialImpl PureShimura.BinaryPolynomialImpl.W Matrix Module PureShimura.L Filter
open PureShimura.Lie (Sub)

variable {n c₀ : ℕ} {L : LieLattice n} {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
local notation3 "∀* "(...)", "r:(scoped p => Filter.Eventually p (hyperfilter ℕ : Filter ℕ)) => r
section
variable {q : (ℕ → ℂ) →+* K} {hs : Function.Surjective q} {hq : ∀ a b, q a = q b ↔ ∀* k, a k = b k}
  {O : ℕ → ValuationSubring ℂ} {β : ℕ → ℂ}
set_option maxHeartbeats 800000 in
include hs hq in
theorem filterEqOne (matrixInProof_6 : CharZeroIsAlgClosedCondition_34) {J} (hJImpl : J ∈ pts L) {U : ℕ → subringInProof_5 n ℂ} (d : ∀ k, Loc L ι c₀ (O k) (β k) (U k)) (s : ∀ k, MatrixLocCondition (d k))
    (hQ : ∀ r : ℚ, ∀* k, β k * r ∈ O k) : ∃ k, submonoidInProof_5 L (O k) (β k ^ (k + 1)) (U k) := by_contra fun h => by
  simp only [submonoidInProof_5, not_exists, not_forall] at h
  choose x x1 x2Impl powBoundInProof_2 using h
  have hβ := fun k => (d k).aevalIdentity.1
  have z : ∀ k, β k ≠ 0 := fun k z => powBoundInProof_2 k fun i => by simp [z]
  have := charZero_of_injective_ringHom (q.comp (Pi.constRingHom ℕ ℂ)).injective
  have := vanishingIdealIff hs
  replace hQ : ∀ r : ℚ, (r : K) ∈ ring hs hq hβ := fun r =>
    ⟨_, ⟨1, by simpa using hQ r⟩, map_ratCast (q.comp (Pi.constRingHom ℕ ℂ)) r⟩
  have := charZero_of_injective_ringHom ((IsLocalRing.residue _).comp ((Rat.castHom K).codRestrict _ hQ)).injective
  have s1 : ∀ {M : Type} [MulAction ℂ M] k j (a : M), β k • β k ^ j • a = β k ^ (j + 1) • a := fun k j a => by
    rw [pow_succ', mul_smul]
  refine (singleIdentitySumMem (hs := hs) (hq := hq) (hβ := hβ) (x := x)).not.2 (fun ⟨j, h⟩ => ?_) fun i => by_contra fun ht => ht ?_
  · obtain ⟨k, a, b⟩ := (h.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop j))).exists
    exact powBoundInProof_2 k fun i => powBoundInProof_11 hβ (Nat.le_succ_of_le b) (a i)
  choose 𝔱 t1 t2 t3Impl using fun k => (d k).tor.2.2
  choose f f1 f2 using fun k => sumEqX (S := {z ∈ (d k).Z | Zd c₀ (ad L ℂ z)}) ⟨zero_mem _, by
    rw [Zd, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul]; simp [valueEqZero]⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : MatrixMvPolynomialCondition n K →ₗ[K] Matrix ι ι K, ∀ y, ρ (u q y) = matrixInProof_133 q fun k => (d k).ρ (y k) :=
    ⟨Fintype.linearCombination K fun p => matrixInProof_133 q fun k => (d k).ρ (Pi.single p 1), fun y => (matrixIdentity_829 q y _).trans
      (congrArg _ (funext fun k => by simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']))⟩
  let g : (∀ k, (d k).Γ) →* GL (Fin n) K × GL ι K := .prod
    (MonoidHom.toHomUnits ⟨⟨fun γ => matrixInProof_133 q fun k => (γ k).1.1, map_one (matrixInProof_133 q)⟩, fun _ _ => map_mul (matrixInProof_133 q) _ _⟩)
    (MonoidHom.toHomUnits ⟨⟨fun γ => matrixInProof_133 q fun k => (γ k).1.2, map_one (matrixInProof_133 q)⟩, fun _ _ => map_mul (matrixInProof_133 q) _ _⟩)
  refine one_mul (u q x i) ▸ mvPolynomialIffHyperfilter (hs := IsLocalRing.residue_surjective) matrixInProof_6 hJImpl hQ ht (c₀ := c₀) ⟨mulEqDiagonal hs (d · |>.Z),
    mulEqDiagonal hs (d · |>.𝔢), mulEqDiagonal hs (d · |>.𝔰), fun χ => matrixInProof_133 q fun k => (d k).e χ, ρ, g.range, ⟨⟨monoUltrafilter hq (d · |>.hasDerivAtGtDet.ssImpl.1),
      monoUltrafilter hq (d · |>.hasDerivAtGtDet.ssImpl.2.1), monoUltrafilter hq (d · |>.hasDerivAtGtDet.ssImpl.2.2.1), (lamLeB (d · |>.hasDerivAtGtDet.ssImpl.2.2.2)).trans supLeComapMem.ge⟩,
      ?_, ?_, (surjectiveInProof_33 hs).forall.2 fun a => ?_⟩, ⟨.map _ ⟨⟨fun χ => funext fun k => (d k).tor.1.idem χ, fun χ ψ e =>
        funext fun k => (d k).tor.1.ortho e⟩, funext fun k => (Finset.sum_apply k _ _).trans (d k).tor.1.complete⟩,
      fun χ => (congrArg (DiagonalMvPolynomialCondition _) (one_smul K _)).mpr <| matrixIffPow_2.2 ⟨1, .of_forall fun k => (pow_one (β k)).symm ▸ (d k).tor.2.1 χ⟩, mulEqDiagonal hs 𝔱,
      lamLeB t1, ?_, ?_⟩, ⟨one_mem _, ?_⟩, ⟨?_, ?_⟩, ?_⟩ (show SingleLieSubalgebraCases _ (fun γ : g.range => γ.1.2.1) (ρ '' mulEqDiagonal hs U)
        from fun W => ?_) _ ⟨x, .of_forall x1, rfl⟩ ?_ i
  · rw [supLeComapMem, supLeComapMem]
    constructor <;> rintro _ ⟨a, p, rfl⟩
    exacts [(iffUltrafilterEventuallyImp hq).2 (p.mono fun k => (d k).hasDerivAtGtDet.mvPolynomialNeAeval.1 _), (iffUltrafilterEventuallyImp hq).2 (p.mono fun k => (d k).hasDerivAtGtDet.mvPolynomialNeAeval.2 _)]
  · rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, e⟩ := (p.mono fun k m => f2 k _ ((d k).hasDerivAtGtDet.int m)).choice
    rw [← (rangeIdentity_8 hq (x := ∑ i, (c · i) • (f · i))).2 (e.mono fun k a =>
      (Finset.sum_apply k _ fun i => (c · i) • (f · i)).trans a), map_sum]
    refine sum_mem fun i _ => map_smulₛₗ (u q) _ _ ▸ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨_, .of_forall fun k => (f1 k i).1, rfl⟩, (congrArg (Zd c₀) (matrixIdentity_757 q (f · i))).mpr ?_⟩)
    exact (polynomialIdentity_48 (matrixInProof_133 q) (fun k => ad L ℂ (f k i)) (residueIdentity c₀)).trans ((congrArg (matrixInProof_133 q) (funext fun k =>
      (polynomialIdentity_48 (Pi.evalRingHom (fun _ => FlipCondition n ℂ) k) (fun k => ad L ℂ (f k i)) _).symm.trans (f1 k i).2)).trans (map_zero _))
  · rw [supLeComapMem, supLeComapMem, iffUltrafilterEventuallyImp hq, iffUltrafilterEventuallyImp hq]
    exact fun p => p.mono fun k => (d k).hasDerivAtGtDet.fx _
  · rintro _ ⟨a, p, rfl⟩ c
    exact ⟨a, ((iffUltrafilterEventuallyImp hq).1 c).mp (p.mono fun k => t2 k _), rfl⟩
  · rw [supLeComapMem]
    rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, e⟩ := (p.mono fun k m => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (t3Impl k _ m)).choice
    exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨u q c, (matrixIdentity_829 q c _).trans (((matrixIff_23 hq).2 e).trans (matrixIdentity_757 q a).symm)⟩
  · rintro _ ⟨y, p, rfl⟩ h
    choose a a1 a2 a3 using fun k => powMemO (O := O k) LinearMap.id (fun _ h => h) (d k).𝔢
      (dotProductBilin ℂ ℂ (y k) ∘ₗ (isKillingDistinct L ℂ).mulVecLin)
    obtain ⟨j, r⟩ := submoduleIffSub.1 (traceIdentityMatrixIdentityGt q y a ▸ h _ ⟨a, .of_forall a1, rfl⟩ (singleIdentitySumMem.2 ⟨0, .of_forall (by simpa using a2)⟩))
    exact (congrArg (subalgebraInProof _) (one_smul K _)).mpr <| singleIdentitySumMem.2 ⟨j + 1, p.mp (r.mono fun k v w => s1 k j (y k) ▸ (d k).aevalIdentity.2 _
      (Submodule.smul_mem _ _ w) fun b m l => smul_dotProduct (β k ^ j) (y k) _ ▸ a3 k _ v b m l)⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, r, rfl⟩ e
    rw [hρ, hρ, matrixIff_23 hq] at e
    exact (rangeIdentity_8 hq).2 (e.mp (r.mp (p.mono fun k v w => (d k).rep.1 v w)))
  · rintro _ ⟨y, p, rfl⟩
    rw [one_smul, hρ]
    have v := fun j => p.mono fun k w => (d k).rep.2 _ (Submodule.smul_mem _ (β k ^ j) w)
    simp only [map_smul, s1] at v
    refine ⟨?_, fun h => (singleIdentitySumMem.1 h).elim fun j r => matrixIffPow_2.2 ⟨j + 1, r.mp ((v j).mono fun k w => w.2.1)⟩, fun h => ?_⟩
    · rintro _ ⟨b, r, rfl⟩
      rw [Lie.colIdentity, matrixIdentityMatrixGt, hρ, hρ, ← map_mul, ← map_mul, ← map_sub, matrixIff_23 hq]
      exact r.mp (p.mono fun k w => ((d k).rep.2 _ w).1 _)
    choose A a1 a2 a3 using fun k => powMemO (O := O k) (κ := ι × ι) (LinearMap.pi fun p => entryLinearMap ℂ ℂ p.1 p.2)
      (fun _ h => Matrix.ext fun i j => congrFun h (i, j)) ((U k).map (d k).ρ)
      (traceLinearMap ι ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ ((d k).ρ (y k)))
    choose a a1 e using a1
    obtain rfl := funext e
    have := h _ ⟨a, .of_forall a1, rfl⟩
    rw [hρ, matrixEqTrace_6] at this
    obtain ⟨j, r⟩ := submoduleIffSub.1 (this (matrixIffPow_2.2 ⟨0, .of_forall fun k i j => mul_mem (pow_mem (hβ k) 0) (a2 k (i, j))⟩))
    exact matrixIffPow_2.2 ⟨j + 1, r.mp ((v j).mono fun k w r => w.2.2 fun b m l => by
      rw [smul_mul_assoc, trace_smul]; exact a3 k _ r _ ⟨b, m, rfl⟩ fun p => l p.1 p.2)⟩
  · rintro _ ⟨γ, rfl⟩
    have v := fun k => (d k).grp _ (γ k).2
    refine ⟨matrixIffPow_2.2 ⟨0, .of_forall (by simpa using fun k => (v k).1)⟩,
      matrixIffPow_2.2 ⟨0, .of_forall (by simpa using fun k => (v k).2.1)⟩, ?_⟩
    rintro _ ⟨y, p, rfl⟩
    change matrixInProof_133 q _ *ᵥ _ ∈ _ ∧ (_ → matrixInProof_133 q _ *ᵥ _ ∈ _) ∧ matrixInProof_133 q _ * _ = ρ (matrixInProof_133 q _ *ᵥ _) * matrixInProof_133 q _
    rw [matrixIdentity_617, hρ, hρ, supLeComapMem, yMemSubmoduleMatrix hq, yMemSubmoduleMatrix hq, yMemSubmoduleMatrix hq, ← map_mul, ← map_mul, matrixIff_23 hq, ← Ultrafilter.eventually_imp,
      ← eventually_and, ← eventually_and]
    exact p.mono fun k => (v k).2.2 _
  · obtain ⟨e, e1, e2⟩ := inrBound (ring hs hq (β := 1) fun k => one_mem (O k)) LinearMap.id (fun _ h => h) W
    obtain ⟨E, hE⟩ : ∃ E, matrixInProof_133 q E = (of e)ᵀ := (hs.comp_left.comp_left (of e)ᵀ).elim fun E r =>
      ⟨fun k => of fun i j => E i j k, Matrix.ext (congrFun₂ r)⟩
    have v : ∀ w, matrixInProof_133 q E *ᵥ w = ∑ p, w p • e p := fun w => hE ▸ (mulVec_transpose _ _).trans (vecMul_eq_sum _ _)
    have v1 := fun w => (v w).symm ▸ sum_mem fun p _ => W.smul_mem (w p) (e1 p).1
    have v2 := fun w m => (v w).trans (e2 w m).symm
    obtain ⟨_, hBoundedDegreeIdentity_2⟩ := (matrixIffPow_2 (hs := hs) (hq := hq) (β := 1) (hβ := fun k => one_mem (O k)) (X := E)).1
      (by rw [hE]; exact fun i j => (e1 j).2 i)
    simp only [Pi.one_apply, one_pow, one_smul] at hBoundedDegreeIdentity_2
    have k : ∀ X, (1 - matrixInProof_133 q E) * matrixInProof_133 q X * matrixInProof_133 q E = matrixInProof_133 q ((1 - E) * X * E) := fun X => by
      rw [map_mul, map_mul, map_sub, map_one]
    refine ⟨_, matrixIffPow_2.2 ⟨0, by simpa using hBoundedDegreeIdentity_2⟩, v1, v2, g.rangeRestrict_surjective.comp_left.forall.2 fun σ a => ?_⟩
    rintro _ ⟨_, ⟨y, p, rfl⟩, rfl⟩ l
    rw [hρ] at l ⊢
    obtain ⟨j, l⟩ := matrixIffPow_2.1 l
    rw [k]
    refine (matrixIffPowNeZero z).2 fun j' => ?_
    filter_upwards [p, l, hBoundedDegreeIdentity_2, (matrixIff_23 hq (X := E * E)).1 ((map_mul _ _ _).trans (ext_iff_mulVec.2 fun w =>
      (mulVec_mulVec _ _ _).symm.trans (v2 _ (v1 w)))), starIffHyperfilter (P := fun k (γ : (d k).Γ) => ∃ i,
        (1 - E k) * ((σ i k)⁻¹ * γ).1.2.1 * E k ∈ smImpl (O k) (pow_ne_zero (j + 1 + j') (z k)) ∧
        (1 - E k) * (γ⁻¹ * σ i k).1.2.1 * E k ∈ smImpl (O k) (pow_ne_zero (j + 1 + j') (z k))) fun γ => by
      obtain ⟨i, a⟩ := a (g.rangeRestrict γ)
      simp only [Function.comp, ← map_inv, ← map_mul] at a
      exact (((matrixIffPowNeZero z).1 ((congrArg (MatrixSymCondition _) (k fun k => (((σ i)⁻¹ * γ) k).1.2)).mp a.1) _).and ((matrixIffPowNeZero z).1
        ((congrArg (MatrixSymCondition _) (k fun k => ((γ⁻¹ * σ i) k).1.2)).mp a.2) _)).mono fun k a => ⟨i, a⟩] with k p l hBoundedDegreeIdentity_2 eeImpl a i j₁
    have := s k _ _ _ hBoundedDegreeIdentity_2 eeImpl (σ · k) a _ (Submodule.smul_mem _ _ p) (map_smul (d k).ρ _ _ ▸ l) i j₁
    rw [map_smul, s1, mul_smul_comm, smul_mul_assoc, pow_add _ _ j', Matrix.smul_apply, smul_eq_mul, map_mul, map_mul] at this
    exact lt_of_mul_lt_mul_left' this
  rintro _ ⟨a, p, rfl⟩ h
  exact traceIdentityMatrixIdentityGt q x a ▸ submoduleIffSub.2 ((singleIdentitySumMem.1 h).imp fun j r => r.mp (p.mono fun k v w => by
    simpa [mulVec_smul] using x2Impl k _ (Submodule.smul_mem _ (β k ^ j) v) w))
end
theorem existsValuationSubringLoc (matrixInProof_6 : CharZeroIsAlgClosedCondition_34) (hJImpl : (pts L).Nonempty) : ∃ c : ℕ, ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), MatrixLocCondition d →
    submonoidInProof_5 L O ((c.factorial * β) ^ c) U := by_contra fun h => by
  simp only [not_exists, not_forall] at h
  choose O β U d s h using fun k => h (k + 1)
  refine (filterEqOne (q := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)) (hs := Quotient.mk_surjective) (hq := fun _ _ => Germ.coe_eq)
    matrixInProof_6 hJImpl.choose_spec (fun k => up (d k) (natCast_mem _ (k + 1).factorial)) (fun k => (s k).up _) fun r => Nat.hyperfilter_le_atTop
        ((eventually_ge_atTop r.den).mono fun k l => ?_)).elim h
  obtain ⟨m, e⟩ := Nat.dvd_factorial r.den_pos (Nat.le_succ_of_le l)
  rw [e, show ((r.den * m : ℕ) : ℂ) * β k * r = m * β k * r.num by
    rw [← Rat.cast_intCast r.num, ← Rat.mul_den_eq_num]; push_cast; ring]
  exact mul_mem (mul_mem (natCast_mem _ _) (d k).aevalIdentity.1) (intCast_mem _ _)

theorem FrameConditionCondition.mono {F G : ℕ → ℕ} (h : FrameConditionCondition F) (l : F ≤ G) : FrameConditionCondition G := fun n L ι _ _ c₀ R b h1 h2 h3 h4 hJImpl =>
  (h n L ι c₀ R b h1 h2 h3 h4 hJImpl).imp fun _ p => ⟨p.1.trans (l R), p.2⟩
theorem matrixLeRfl (matrixInProof_6 : CharZeroIsAlgClosedCondition_34) (v2 : PureShimuraBounds.K.Vright) {F : ℕ → ℕ} (lF : id ≤ F) (differentiableOnGtEval : IntermediateFieldCountableCondition F) : FrameConditionCondition (A 1 ∘ F) :=
    fun n L ι _ _ c₀ R b h1 h2 h3 h4 hJImpl => by
  obtain ⟨c, h⟩ := existsValuationSubringLoc (ι := ι) (c₀ := c₀) matrixInProof_6 hJImpl
  refine ⟨_, le_rfl, fun O β U d s x p q i => by_contra fun t => t ?_⟩
  exact v2 _ _ O c (b.trans (lF R)) (differentiableOnGtEval n L ι c₀ R b h1 h2 h3 h4) (fun x y u u' a a' m => polynomialIff_7.2 ((polynomialIff_7.1 m).mvPolynomialIdentity
    ((O.valuation_le_one_iff _).1 a.le) ((O.valuation_le_one_iff _).1 a'.le))) (fun β _ y m => by
      obtain ⟨U, d, s, x, p, q, i, rfl : y = _⟩ := polynomialIff_7.1 m
      exact h O β U _ s x p q i) β d.aevalIdentity.1 _ (polynomialIff_7.2 ⟨U, d, fun _ z _ => evalLePow_2 _ (valuationBound_78 s) z t, x, p, q, i, rfl⟩)
theorem submoduleSubfield_3 (k : ℕ) : id ≤ A k := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k
theorem fderivLeNonnegative (matrixInProof_6 : CharZeroIsAlgClosedCondition_34) (v2 : PureShimuraBounds.K.Vright) {F : ℕ → ℕ} (g : submoduleCompletion F) (differentiableOnGtEval : IntermediateFieldCountableCondition F) : FrameConditionCondition (casesZero F) :=
  have lF : id ≤ F := (submoduleSubfield_3 9).trans g.le
  (matrixLeRfl matrixInProof_6 v2 lF differentiableOnGtEval).mono fun R => ((submoduleSubfield_3 8 _).trans (g.le (F R))).trans ((Function.id_le_iterate_of_id_le lF 97 _).trans_eq
    (Function.iterate_add_apply F 97 2 R).symm)

end PureShimuraBounds.SubgroupEquivSubCondition
