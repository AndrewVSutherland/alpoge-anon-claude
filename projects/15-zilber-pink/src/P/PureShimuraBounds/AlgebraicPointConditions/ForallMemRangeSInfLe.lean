import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjointAckConditionCondition
import P.PureShimuraBounds.AlgebraicPointConditions.TrdegSubmoduleCondition
import P.PureShimuraBounds.AlgebraicPointConditions.DifferentiableOnIdentity
import P.MixedShimuraVarieties.LieAlgebraLifts.MkMulMkReindexAlgEquiv
import P.PureShimuraVarieties.ProjectiveEmbeddings.CutOutInWeight

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.G
open PureShimura PureShimura.mvPolynomialInProof_2 PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition Matrix MvPolynomial Set PureShimuraBounds.U.polynomialInProof_3
open SiegelOptimalBounds (MvPolynomialEvalCondition_5 SubfieldWittVectorCondition)
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity ClosedConditionDimCondition_2)
variable {D D' E : Dt} {M R d δ : ℕ} {K : IntermediateField ℚ ℂ} {κ : Type} [Fintype κ]

section
omit [Fintype κ]
variable {x y z : κ → ℂ}
theorem invNeZeroSmulSmul (h : IdealIndRenameBindData x y) : IdealIndRenameBindData y x := let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem mulNeZeroSmulSmul (h : IdealIndRenameBindData x y) (h' : IdealIndRenameBindData y z) : IdealIndRenameBindData x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem aevalIff_7 {c} (a : x c ≠ 0) (y0Impl : y ≠ 0) : IdealIndRenameBindData x y ↔ ∀ i, eval y (X i - C (x i / x c) * X c) = 0 := by
  simp only [map_sub, map_mul, eval_X, eval_C, sub_eq_zero]
  refine ⟨fun ⟨s, _, e⟩ i => by simp only [e, Pi.smul_apply, smul_eq_mul]; field_simp, fun h => ?_⟩
  have e : y = (y c / x c) • x := funext fun i => by rw [h i, Pi.smul_apply, smul_eq_mul]; ring
  exact ⟨_, fun b => y0Impl (by rw [e, b, zero_smul]), e⟩
theorem aevalIdentity_122 {S : Subfield ℂ} {a : ℂ} (h : a ∈ S) (i c : κ) : SubfieldWittVectorCondition S 1 (X i - C a * X c) := by
  classical
  have k : ∀ (i : κ) m, (X i : MvPolynomial κ ℂ).coeff m ∈ S := fun i m => by
    rw [X, coeff_monomial]
    split_ifs
    exacts [one_mem _, zero_mem _]
  exact ⟨⟨1, le_rfl, (isHomogeneous_X ℂ i).sub (isHomogeneous_C_mul_X a c)⟩, fun m => by
    rw [coeff_sub, coeff_C_mul]; exact sub_mem (k i m) (mul_mem h (k c m))⟩
end
theorem bMemV_2 {B : Type} {Y V : Set B} {θ : B → κ → ℂ} {S : Set ℂ} (h : MvPolynomialEvalCondition_5 Y θ S δ V) {σ : ℂ ≃+* ℂ} (f : ∀ z ∈ S, σ z = z)
    {a b} (u : a ∈ V) (w : b ∈ Y) (p : IdealIndRenameBindData (fun i => σ (θ a i)) (θ b)) : b ∈ V := by
  obtain ⟨T, t, rfl⟩ := h
  obtain ⟨s, -, e⟩ := p
  refine ⟨w, fun P m => ?_⟩
  obtain ⟨⟨k, -, q⟩, c⟩ := t P m
  have := (map_eval σ.toRingHom _ P).symm.trans ((congrArg _ (u.2 P m)).trans (map_zero _))
  rw [show map σ.toRingHom P = P from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans (f _ (c n))] at this
  rw [e]
  exact (mvPolynomialIdentity_11 q s _).trans (mul_eq_zero_of_right _ this)
theorem countableToSubfield (h : FinitelyGeneratedOfDegree d K) : Countable K.toSubfield ∧ 0 < d := by
  obtain ⟨m, t, L, -, h1, h2, rfl⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max
    (IntermediateField.adjoin ℚ (range t)) L).trans (max_le ((IntermediateField.cardinalMk_adjoin_le _ _).trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact ⟨this, Module.finrank_pos.trans_le h2⟩
theorem zMembership_21 (fl : PureShimuraBounds.K.ContainsSpecialLinearNcardCondition) (b : ContainsSpecialLinearImpl R) (h : FinitelyGeneratedOfDegree d K) : ∃ K', FinitelyGeneratedOfDegree (d * A 1 R) K' ∧ K ≤ K' ∧ ∀ z, IsAlgebraicSubringCondition R z → z ∈ K' := by
  obtain ⟨-, -, ζ, ⟨P, p0, p1, -, p2⟩, i, e, -⟩ := fl R {z | IsAlgebraicSubringCondition R z} b fun _ => id
  obtain ⟨m, t, L, a1, a2, a3, rfl⟩ := h
  have j : IsIntegral (IntermediateField.adjoin ℚ (range t)) ζ := i.tower_top
  have := IntermediateField.adjoin.finiteDimensional j
  exact ⟨_, ⟨m, t, L ⊔ IntermediateField.adjoin _ {ζ}, a1, IntermediateField.finiteDimensional_sup _ _,
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul a3 ((IntermediateField.adjoin.finrank j).trans_le
      ((Polynomial.natDegree_le_of_dvd (minpoly.dvd _ ζ ((Polynomial.aeval_map_algebraMap _ ζ P).trans p2))
        (Polynomial.map_ne_zero_iff (RingHom.injective_int _) |>.2 p0)).trans (Polynomial.natDegree_map_le.trans p1)))), rfl⟩,
    fun _ u => le_sup_left (a := L) u, fun z u => (IntermediateField.adjoin_simple_le_iff
      (K := (L ⊔ IntermediateField.adjoin _ {ζ}).restrictScalars ℚ)).2 (le_sup_right (a := L) (IntermediateField.mem_adjoin_simple_self _ ζ)) (e.ge (IntermediateField.subset_adjoin ℚ _ u))⟩
theorem powBoundInProof_29 {x y n m a : ℕ} (hRLeY : 3 ≤ y) (h : x ≤ y ^ n) (l : m ≤ a) : (x + 2) ^ m ≤ y ^ ((n + 1) * a) := by
  have := Nat.one_le_pow n y (by omega)
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (by rw [pow_succ]; nlinarith) m).trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) l)
theorem univSubMembership {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯} (lv : F.CanonicalHeightsImpl) (B : D.Base M θ 𝒯) {p} (u : p ∈ D.X) : MvPolynomialEvalCondition_5 D.X θ univ 1 (fixedFieldMemIcc (D.subMembership M) {p}) := by
  obtain ⟨c, a⟩ := Function.ne_iff.1 (B.model.ne p u)
  refine ⟨_, forall_mem_range.2 fun i => aevalIdentity_122 (S := ⊤) (a := θ p i / θ p c) trivial i c, Set.ext fun y => ⟨?_, fun w =>
    ((B.sep p u y w.1).1 ((aevalIff_7 a (B.model.ne y w.1)).2 (forall_mem_range.1 w.2))).imp fun _ k => ⟨k.1, p, rfl, k.2⟩⟩⟩
  rintro ⟨γ, g, _, rfl, rfl⟩
  have w := arithmeticActionMembership lv g u
  exact ⟨w, forall_mem_range.2 ((aevalIff_7 a (B.model.ne _ w)).1 ((B.sep _ u _ w).2 ⟨γ, g, rfl⟩))⟩
theorem subMembership_30 (lv : F.CanonicalHeightsImpl) (fr : SubringAddSubgroupCondition) (ho : CastGtContinuousOnCondition) {r : ℕ} {θ : Fin r → FrameMatrix D.L D.y₀ → ℂ} {ζ} (m : ModelInProof D.L D.y₀ θ M R ζ) {p}
    (h : Over D.L D.y₀ θ K p) : CutOutOverField D.L D.y₀ θ K (1 : ℕ) (fixedFieldMemIcc (D.subMembership M) {p}) := by
  obtain ⟨e, e0, e1, e2, -⟩ := AlgebraicNumbersMatrixIntermediate.subfieldIff (Γ := D.subMembership M) lv fr ho fun _ u => subMembershipMembership lv (subgroupEquiv_2 lv u)
  obtain ⟨k, -, -, f, -⟩ := m.form
  choose φ f1 f2 using fun i => e2 _ k (f i)
  have q : ∀ y ∈ D.X, ∀ x, x ∈ cone D.L D.y₀ θ {y} ↔ IdealIndRenameBindData (fun i => φ i y) x := fun y u x =>
    have o : ∀ G, IsFrame D.L D.y₀ y G → IdealIndRenameBindData (fun i => θ i G) fun i => φ i y := fun G g =>
      ⟨_, pow_ne_zero k (e0 y G g), funext fun i => (f2 i y G g).symm.trans (mul_comm _ _)⟩
    ⟨fun ⟨_, a, G, g, s⟩ => mulNeZeroSmulSmul (invNeZeroSmulSmul (o G (a ▸ g))) s, fun s => (e1 y u).elim fun G g => ⟨y, rfl, G, g, mulNeZeroSmulSmul (o G g) s⟩⟩
  have r : ∀ x : Fin r → ℂ, IdealIndRenameBindData x x := fun x => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have n : ∀ y ∈ D.X, ∀ x ∈ cone D.L D.y₀ θ {y}, x ≠ 0 := fun y u x ⟨_, a, b⟩ z => m.ne ⟨_, a ▸ u, z ▸ b⟩
  have n' := fun y u => n y u _ ((q y u _).2 (r _))
  obtain ⟨c, a⟩ := Function.ne_iff.1 (n' p h.1)
  replace a := fun {y} => aevalIff_7 (x := fun i => φ i p) (y := y) a
  refine ⟨_, forall_mem_range.2 fun i => let t := aevalIdentity_122 (S := K.toSubfield) (h.2 _ ((q p h.1 _).2 (r _)) i c) i c
    ⟨Nat.cast_le.2 (t.1.elim fun _ w => w.2.totalDegree_le.trans w.1), t.2⟩, Set.ext fun y => ⟨?_, fun w => ?_⟩⟩
  · rintro ⟨γ, g, _, rfl, rfl⟩
    have w := arithmeticActionMembership lv g h.1
    have o := funext fun i => (f1 i).2.1 γ g _ h.1
    exact ⟨w, forall_mem_range.2 fun i x t => (a (n _ w x t)).1 (mulNeZeroSmulSmul ⟨_, fun z => n' _ w (o.trans
      (funext fun i => mul_eq_zero_of_left z _)), o⟩ ((q _ w x).1 t)) i⟩
  · have o := (a (n' y w.1)).2 fun i => w.2 _ ⟨i, rfl⟩ _ ((q y w.1 _).2 (r _))
    exact (m.sep p h.1 y w.1 (Set.ext fun x => (q p h.1 x).trans (Iff.trans ⟨mulNeZeroSmulSmul (invNeZeroSmulSmul o), mulNeZeroSmulSmul o⟩
      (q y w.1 x).symm))).imp fun _ t => ⟨t.1, p, rfl, t.2⟩
theorem finiteDimensionalLeToSubfield (n1 : SiegelModularVarieties.F.submoduleMatrix) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (lv : F.CanonicalHeightsImpl) (subringInProof_18 : CharZeroFamCondition_2) (psImpl : SubMembershipClosedCondition) (fr : MatrixIsHomogeneousCondition) (al : CharZeroFamCondition) (ms : ContainsSpecialLinearMinpoly) {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯}
    (l : subringInProof M R) (sd : mvPowerSeries_3 D R) (B : D.Base M θ 𝒯) {ζ c k} (h : PureShimuraBounds.F.SubMembershipClosedCondition_2 D M θ ζ c k) (f : FinitelyGeneratedOfDegree d K) (z : ζ ∈ K) {p}
    (v : MvPolynomialEvalCondition_5 D.X θ K δ (fixedFieldMemIcc (D.subMembership M) {p})) : ∃ γ ∈ D.subMembership M, SubmoduleSpanCondition (D.subDep (arithmeticAction γ p)) (((c δ 1 * d) ^ k + 2) ^ A 9 R) := by
  have g : D.subMembership M ≤ D.subMembership 1 := fun _ u => subMembershipMembership lv (subgroupEquiv_2 lv u)
  have cl := fun W => (fr D _ g W).trans ((psImpl D _ g).2.1 W)
  have w := (cl _).2 ((subringInProof_18 D M _ θ 𝒯 l.1 l.2.1 B _).1 (closedUniv v).1)
  have o : p ∈ fixedFieldMemIcc (D.subMembership M) {p} := xInclusion _ _ rfl
  have i : ∀ Y, fixedFieldMemIcc (D.subMembership M) Y = Y → p ∈ Y → fixedFieldMemIcc (D.subMembership M) {p} ⊆ Y := fun Y a b _ ⟨γ, u, _, s, t⟩ => t ▸ inrBoundIdentity.1 a γ u _ (s ▸ b)
  obtain ⟨-, _, -, -, h⟩ := (h _ le_rfl g _ w).2 δ d 1 K one_pos f z v
  obtain ⟨-, _, s, T, t1, t2, rfl⟩ := h _ ⟨⟨w, ⟨p, o⟩, fun Y Z a b u => (u o).imp (i Y ((cl Y).1 a).2) (i Z ((cl Z).1 b).2)⟩,
    subset_rfl, fun _ _ a b => (a.2 b).elim⟩
  obtain ⟨γ, u, x, m, rfl⟩ := s.1.2 o
  have a : D.IntegralIdentityLogCondition _ x := ⟨m.1, t2, m.2⟩
  have b := L.subDep_2 m.1
  refine ⟨_, inv_mem u, (arithmeticActionIdentity_2 γ x).symm ▸ ms D R sd.1 sd.2.1 _ x _ a ?_ (Submodule.span_mono (forall_mem_image.2 fun y j =>
    ⟨Submodule.subset_span ⟨y, j, rfl⟩, y, rfl, fun i => by exact_mod_cast t1 y j i⟩))⟩
  rw [← (al D M _ θ 𝒯 l.1 l.2.1 B _ x (L.submoduleSpanInduction a)).2, Dt.sd, ← (al D M _ θ 𝒯 l.1 l.2.1 B _ x (L.submoduleSpanInduction b)).2, ← (submoduleSubmoduleIdentity a).2,
    ← (submoduleSubmoduleIdentity b).2]
  exact (n1 _ _ _ (kroneckerMapEqTrace _ _ _ θ 𝒯 B.model).1).2.2.2.1 _ _ (s.2 ⟨⟨_, b.2.1, ⟨x, b.1, b.2.2⟩, rfl⟩,
    i _ (equivMulRight le_rfl _) ⟨γ, u, x, ⟨b.1, b.2.2⟩, rfl⟩⟩)
theorem subalgebraIdentity_3 (f : Fin D.n → Fin E.n) (colIdentity : ∀ x y, (fun a => (ad E.L ℚ x *ᵥ y) (f a)) = ad D.L ℚ (fun a => x (f a)) *ᵥ fun a => y (f a))
    (m : ∀ z ∈ E.X, (fun a => z (f a)) ∈ D.X) (b : ContainsSpecialLinearImpl R) : ∃ α, subalgebraInProof_3 R α ∧ submoduleInProof_31 E D α 0 ∧ ∀ z, matrixInProof_4 α *ᵥ z + 0 = fun a => z (f a) := by
  have k : ∀ z : MatrixMvPolynomialCondition E.n ℚ, (of fun a k => if f a = k then 1 else 0) *ᵥ z = fun a => z (f a) := fun z => funext fun a => by
    simp [mulVec, dotProduct]
  have k' : ∀ z, matrixInProof_4 (of fun a k => if f a = k then 1 else 0) *ᵥ z + 0 = fun a => z (f a) := fun z => funext fun a => by
    simp [matrixInProof_4, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  refine ⟨_, fun a k => leTransPolynomial b (by simp only [of_apply]; split_ifs <;> simp), ⟨fun x => ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, colIdentity], ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩,
    fun z u => k' z ▸ m z u⟩, k'⟩
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(TorCondition.submoduleMemBot (algebraMapIdentity D)).2.1, zero_mem _⟩ : D.subDep 0 ≤ ⊥) u), mulVec_zero]
theorem existsLeSelfAddSum (h : mvPowerSeries_3 D R) : ∃ (E : Dt) (e : Fin D.n ⊕ Fin D.n ≃ Fin E.n), SubgroupZModCondition_2 e ∧ mvPowerSeries_3 E (R + R) := by
  have a := castLeMatrix h (le_self_add (b := R))
  refine ⟨RelAevalAllRelData.sumInProof D D, RelAevalAllRelData.eeImpl _ _, ⟨fun _ _ x x' => RelAevalAllRelData.elimBoundIdentity_6 x x', RelAevalAllRelData.elimBoundIff, rfl⟩, a.1, ⟨add_le_add h.2.1.1 h.2.1.1, fun i j k => ?_⟩,
    fun ⟨i, _⟩ => ?_⟩ <;> obtain ⟨i, rfl⟩ := (RelAevalAllRelData.eeImpl D.n D.n).surjective i
  · obtain ⟨j, rfl⟩ := (RelAevalAllRelData.eeImpl D.n D.n).surjective j
    obtain ⟨k, rfl⟩ := (RelAevalAllRelData.eeImpl D.n D.n).surjective k
    have z : |(0 : ℤ)| ≤ (R + R : ℕ) := Int.natCast_nonneg _
    change |RelAevalAllRelData.elimBound_2 (α := FlipCondition (D.n + D.n) ℤ) _ _ _ _ _| ≤ _
    rw [RelAevalAllRelData.elimBoundEqElim]
    rcases i with i | i <;> refine (congrArg abs (RelAevalAllRelData.fromBlocksIdentity_9 _ j k)).trans_le ?_ <;> rcases j with j | j <;> rcases k with k | k <;>
      first | exact z | exact a.2.1.2 i j k
  · change IsAlgebraicSubringCondition _ (RelAevalAllRelData.elimBound_2 _ _ (RelAevalAllRelData.eeImpl D.n D.n i))
    rw [RelAevalAllRelData.elimBoundEqElim]
    rcases i with i | i <;> exact a.2.2 (i, ())
theorem den (lv : F.CanonicalHeightsImpl) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (subInProof_11 : AddSubgroupMatrixCondition_2) {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : SubgroupZModCondition_2 e) (sd : mvPowerSeries_3 E R) {x} {φ : FlipCondition D.n ℚ}
    (p : ∀ a ∈ D.subDep x, ∀ b ∈ D.subDep x, φ *ᵥ (ad D.L ℚ a *ᵥ b) = ad D.L ℚ (φ *ᵥ a) *ᵥ (φ *ᵥ b)) (z : elimBound_2 e x (matrixInProof_4 φ *ᵥ x) ∈ E.X) {α β Y}
    (g : evalEqZero e α β ∈ E.subMembership M) (t : SubmoduleSpanCondition (E.subDep (arithmeticAction (evalEqZero e α β) (elimBound_2 e x (matrixInProof_4 φ *ᵥ x)))) Y) :
    ∃ N : ℕ, 0 < N ∧ N ≤ (Y + 2) ^ A 9 R ∧ ∀ a, zeroLocusGt a ∈ D.subDep x → ∃ b, (N : ℚ) • φ *ᵥ zeroLocusGt a = zeroLocusGt b := by
  have i := L.subDep_2 ((elimBoundIff h _ _).1 z).1
  have q : ∀ ψ : ℝ →ₗ[ℚ] ℚ, elimBound_2 e (ψ ∘ x) (φ *ᵥ (ψ ∘ x)) = ψ ∘ elimBound_2 e x (matrixInProof_4 φ *ᵥ x) := fun ψ =>
    (congrArg (elimBound_2 e _) (L.matrixIdentity_24 ψ φ x).symm).trans (elimBoundIdentity_5 x _ ψ).symm
  have r := fun a w a' w' => (congrArg (elimBound_2 e (ad D.L ℚ a *ᵥ a')) (p a w a' w')).trans (elimBoundIdentity_2 h _ _ _ _).symm
  rw [← TorCondition.matrixEqArithmeticAction, (mulVecLinArithmeticAction E E _ _ _ ((lv E 1).2 _ (subgroupEquiv_2 lv g)) (TorCondition.submoduleMemBot z)).2.2.2.1] at t
  have k1Impl : E.subDep (elimBound_2 e x (matrixInProof_4 φ *ᵥ x)) ≤ (D.subDep x).map ((toFunElimBound ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := sInf_le ⟨by
    rintro _ ⟨a, w, rfl⟩ _ ⟨a', w', rfl⟩
    exact ⟨_, i.2.1 a w a' w', r a w a' w'⟩, L.toRMemSubmodule.2 fun ψ => ⟨_, L.toRMemSubmodule.1 i.2.2 ψ, q ψ⟩⟩
  have mvPolynomialInProof : D.subDep x ≤ D.subDep x ⊓ (E.subDep (elimBound_2 e x (matrixInProof_4 φ *ᵥ x))).comap ((toFunElimBound ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := sInf_le
    ⟨fun a w a' w' => ⟨i.2.1 a w.1 a' w'.1, (congrArg (· ∈ E.subDep _) (r a w.1 a' w'.1)).mpr ((L.subDep_2 z).2.1 _ w.2 _ w'.2)⟩,
      L.toRMemSubmodule.2 fun ψ => ⟨L.toRMemSubmodule.1 i.2.2 ψ, (congrArg (· ∈ E.subDep _) (q ψ)).mpr (L.toRMemSubmodule.1 (L.subDep_2 z).2.2 ψ)⟩⟩
  have k2Impl : ∀ a b, algebraMapIffMul (evalEqZero e α β) *ᵥ elimBound_2 e a b = elimBound_2 e (algebraMapIffMul α *ᵥ a) (algebraMapIffMul β *ᵥ b) := fun a b => by rw [algebraMapIffMul, castInProof_6, elimBoundIdentity_3]; rfl
  have k3 : ∀ (γ : memPts D.n) a, algebraMapIffMul γ⁻¹ *ᵥ algebraMapIffMul γ *ᵥ a = a := fun γ a => by
    rw [mulVec_mulVec, show algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 from (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
      rw [Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]), one_mulVec]
  obtain ⟨N, n0, n1, n2Impl⟩ := subInProof_11 D D E e h R sd.1 sd.2.1.1 _ _ t fun b ⟨w, w1Impl, w2Impl⟩ => by
    obtain ⟨a, -, rfl⟩ := k1Impl w1Impl
    obtain ⟨y1Impl, y2⟩ := (elimBoundIff_2 _ _ _ _).1 ((k2Impl a (φ *ᵥ a)).symm.trans w2Impl)
    rw [← y2, ← k3 α a, y1Impl, mulVec_zero, mulVec_zero, mulVec_zero]
  refine ⟨N, n0, n1, fun a w => ?_⟩
  obtain ⟨f, hRLeY⟩ := n2Impl (α.1 *ᵥ a) (algebraMapIffMul β *ᵥ φ *ᵥ zeroLocusGt a) ⟨_, (mvPolynomialInProof w).2, (k2Impl (zeroLocusGt a) _).trans (congrArg (elimBound_2 e · _) (TorCondition.castInProof _ a).symm)⟩
  exact ⟨β⁻¹.1 *ᵥ f, by rw [TorCondition.castInProof, ← hRLeY, mulVec_smul]; exact congrArg _ (k3 β _).symm⟩

end PureShimuraBounds.G
