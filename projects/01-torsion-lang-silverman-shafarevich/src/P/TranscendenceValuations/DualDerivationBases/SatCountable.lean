import P.TranscendenceValuations.DualDerivationBases.UncurryL
import P.TranscendenceValuations.DualDerivationBases.GeneralPosition
import P.TranscendenceValuations.UltraproductPlaces.SubringMapsCondition
set_option autoImplicit false

namespace UniformBoundedness.addSubgroupInProof_2
open MvPolynomial Filter ValuationHeightToolkit FunctionFieldHeights Matrix
noncomputable section
variable {σ : UltrafilterTendstoAtTopRepData} {T ι : Type}

def idealIdentity (x : σ.I → T → AlgebraicClosureCarrier) (t : T) : σ.Q := ((fun i => x i t : σ.I → AlgebraicClosureCarrier) : σ.Q)
def IdealIdentitySubalgebraCondition (S : (T → σ.Q) → Prop) : Prop := ∃ c : σ.I → (T → AlgebraicClosureCarrier) → Prop, ∀ x, S (idealIdentity x) ↔ ∀ᶠ i in σ.U, c i (x i)
def subalgebraInProof_50 (σ : UltrafilterTendstoAtTopRepData) (T : Type) : Subalgebra σ.Q ((T → σ.Q) → σ.Q) where
  carrier := {f | ∃ g : σ.I → (T → AlgebraicClosureCarrier) → AlgebraicClosureCarrier, ∀ x, f (idealIdentity x) = ((fun i => g i (x i) : σ.I → AlgebraicClosureCarrier) : σ.Q)}
  mul_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g * g', fun x => (congrArg₂ (· * ·) (a x) (b x)).trans (Germ.coe_mul _ _).symm⟩
  add_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g', fun x => (congrArg₂ (· + ·) (a x) (b x)).trans (Germ.coe_add _ _).symm⟩
  algebraMap_mem' c := ⟨fun i _ => σ.rep c i, fun _ => (σ.aIdentity_12 c).symm⟩
theorem subalgebraMembership_21 (t : T) : (fun x => x t) ∈ subalgebraInProof_50 σ T := ⟨fun _ u => u t, fun _ => rfl⟩
variable {y : (T → σ.Q) → ι → σ.Q} {S S' : (T → σ.Q) → Prop}
theorem aevalMemSubalgebra_2 (h : ∀ j, (fun x => y x j) ∈ subalgebraInProof_50 σ T) (G : MvPolynomial ι σ.Q) : (fun x => aeval (y x) G) ∈ subalgebraInProof_50 σ T :=
  (congrArg (· ∈ subalgebraInProof_50 σ T) (funext fun x => aevalIdentity_160 (Pi.evalAlgHom σ.Q (fun _ => σ.Q) x) (fun j x => y x j) G)).mp
    (eval₂_mem (fun _ _ => (subalgebraInProof_50 σ T).algebraMap_mem _) h)
theorem detMemSubalgebra [Fintype ι] [DecidableEq ι] {A : (T → σ.Q) → Matrix ι ι σ.Q} (h : ∀ l k, (fun x => A x l k) ∈ subalgebraInProof_50 σ T) :
    (fun x => (A x).det) ∈ subalgebraInProof_50 σ T :=
  (congrArg (· ∈ subalgebraInProof_50 σ T) (funext fun x => ((Pi.evalAlgHom σ.Q (fun _ => σ.Q) x).comp (subalgebraInProof_50 σ T).val).map_det _)).mp
    (of fun l k => (⟨_, h l k⟩ : subalgebraInProof_50 σ T)).det.2
theorem repGt_5 [Finite ι] (h : ∀ j, (fun x => y x j) ∈ subalgebraInProof_50 σ T) (R : σ.I → (ι → AlgebraicClosureCarrier) → Prop) :
    IdealIdentitySubalgebraCondition fun x => ∀ᶠ i in σ.U, R i fun j => σ.rep (y x j) i := by
  choose g e using h
  exact ⟨fun i u => R i fun j => g j i u, fun x => eventually_congr ((eventually_all.2 fun j => σ.repIdentity_5 (e j x)).mono fun i q =>
    by rw [funext q])⟩
theorem valueEqZero_446 {f : (T → σ.Q) → σ.Q} (h : f ∈ subalgebraInProof_50 σ T) : IdealIdentitySubalgebraCondition fun x => f x = 0 :=
  h.elim fun g e => ⟨fun i u => g i u = 0, fun x => (e x).congr_left.trans Germ.coe_eq⟩
theorem IdealIdentitySubalgebraCondition.negDotProduct (h : IdealIdentitySubalgebraCondition S) : IdealIdentitySubalgebraCondition fun x => ¬ S x := h.elim fun c e => ⟨fun i u => ¬ c i u, fun x =>
  (not_congr (e x)).trans Ultrafilter.eventually_not.symm⟩
theorem IdealIdentitySubalgebraCondition.depGt (h : IdealIdentitySubalgebraCondition S) (h' : IdealIdentitySubalgebraCondition S') : IdealIdentitySubalgebraCondition fun x => S x ∧ S' x := h.elim fun c e => h'.elim fun c' e' =>
  ⟨fun i u => c i u ∧ c' i u, fun x => (and_congr (e x) (e' x)).trans eventually_and.symm⟩
theorem IdealIdentitySubalgebraCondition.all [Finite ι] {S : ι → (T → σ.Q) → Prop} (h : ∀ j, IdealIdentitySubalgebraCondition (S j)) : IdealIdentitySubalgebraCondition fun x => ∀ j, S j x := by
  choose c e using h
  exact ⟨fun i u => ∀ j, c j i u, fun x => (forall_congr' fun j => e j x).trans eventually_all.symm⟩
theorem isNoetherianNoetherianMem (D : submoduleInProof_22 σ) {y : (T → σ.Q) → Fin (D.M + 1) → σ.Q} (h : ∀ j, (fun x => y x j) ∈ subalgebraInProof_50 σ T) : IdealIdentitySubalgebraCondition fun x => y x ∈ D.P := by
  obtain ⟨s, e⟩ := IsNoetherian.noetherian D.I
  refine (congrArg IdealIdentitySubalgebraCondition (funext fun x => propext (and_congr funext_iff.not (and_congr_left' ?_)))).mpr
    ((IdealIdentitySubalgebraCondition.all fun j => valueEqZero_446 (h j)).negDotProduct.depGt ((IdealIdentitySubalgebraCondition.all fun g : s => valueEqZero_446 (aevalMemSubalgebra_2 h g.1)).depGt
      ((IdealIdentitySubalgebraCondition.all fun j => repGt_5 h fun _ u => ∃ q : ℚ, u j = q).depGt (repGt_5 h fun i u => ∃ (m n : ℕ) (c : AlgebraicClosureCarrier), m < n ∧
        (eNNRealIdentity (D.f i))^[n] u = c • (eNNRealIdentity (D.f i))^[m] u))))
  rw [← e, Submodule.span_le, Subtype.forall]
  rfl
theorem existsExistsSurjectiveNatSat (sat : IsAlgClosedIntermediateField) {N : Type} [Countable N] [Nonempty N] {S : N → (T → σ.Q) → Prop} (h : ∀ n, IdealIdentitySubalgebraCondition (S n))
    (f : ∀ s : Finset N, ∃ x, ∀ n ∈ s, S n x) : ∃ x, ∀ n, S n x := by
  classical
  obtain ⟨ε, u⟩ := exists_surjective_nat N
  choose c e using h
  obtain ⟨t, q⟩ := sat σ _ (fun n => c (ε n)) fun n => by
    obtain ⟨x, q⟩ := f ((Finset.Iic n).image ε)
    rw [show x = idealIdentity fun i t => σ.rep (x t) i from funext fun t => (σ.aIdentity_12 _).symm] at q
    exact ((eventually_all_finset _).2 fun m l => (e _ _).1 (q _ (Finset.mem_image_of_mem ε l))).mono fun i a =>
      ⟨_, fun m l => a m (Finset.mem_Iic.2 l)⟩
  exact ⟨idealIdentity t, u.forall.2 fun n => (e _ _).2 (q n)⟩
theorem gamEqZero_5 [Fintype ι] {v : ι → σ.Q} (z : ∀ i, v i ≠ 0) (h : ∀ i j, σ.gam ![v i, v j] = 0) : σ.gam v = 0 := by
  classical
  obtain _ | ⟨⟨o⟩⟩ := isEmpty_or_nonempty ι
  · exact (congrArg _ (Subsingleton.elim _ _)).trans (σ.gamEqZero 0)
  have : ∀ s : Finset ι, ∃ (κ : Type) (_ : Fintype κ) (b : κ → σ.Q), σ.gam b = 0 ∧ (∃ k, v o = b k) ∧ ∀ i ∈ s, ∃ k, v i = b k := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨Unit, inferInstance, fun _ => v o, σ.gamEqZero _, ⟨(), rfl⟩, by simp⟩
    | insert a s _ ih =>
      obtain ⟨κ, _, b, b0Impl, ⟨k, e⟩, q⟩ := ih
      refine ⟨κ × Fin 2, inferInstance, (v o)⁻¹ • fun p => b p.1 * ![v a, v o] p.2, ?_, ⟨(k, 1), by simp [← e, z]⟩,
        (Finset.forall_mem_insert _ _ _).2 ⟨⟨(k, 0), by simp [← e, z]⟩, fun i m => (q i m).elim fun l u => ⟨(l, 1), ?_⟩⟩⟩
      · rw [σ.gamEqTor _ (inv_ne_zero (z o)), σ.gamIdentity_6 (fun c => z o (e.trans (congrFun c k))) (fun c => z a (congrFun c 0)), b0Impl, h, add_zero]
      · simp [← u, mul_comm (v i), z]
  obtain ⟨κ, _, b, b0Impl, -, q⟩ := this Finset.univ
  exact le_zero_iff.1 ((σ.gamBound_3 (fun c => z o (congrFun c o)) fun i => q i (Finset.mem_univ i)).trans_eq b0Impl)
theorem logLeFinrank {E Q : Type} [Field E] [Field Q] [Algebra E Q] [Countable E] {s : Set Q} (h : s.Countable) :
    Countable (IntermediateField.adjoin E s) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le E s).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 h.le_aleph0) le_rfl))
variable (subgroupInProof_5 : AddSubgroupRowCondition) {D : TwoFamGenSymData σ} {K : IntermediateField D.E σ.Q} {x : Fin (D.M + 1) → σ.Q}
theorem xNeZeroIsHomogeneousXNotMem : X 0 ∉ D.I := fun h => X_ne_zero _ (D.tendstoGtCompletion.1 _ h (isHomogeneous_X _ _))
theorem GeneralPositionImpl.evalIffFilter (g : GeneralPositionImpl D.I K x) : x 0 ≠ 0 := fun e => xNeZeroIsHomogeneousXNotMem (g _ ⟨X 0, map_X _ _⟩ 1 (isHomogeneous_X _ _) ((aeval_X _ _).trans e))
theorem GeneralPositionImpl.smul (g : GeneralPositionImpl D.I K x) {c : σ.Q} (z : c ≠ 0) : GeneralPositionImpl D.I K (c • x) := fun G a e b q =>
  g G a e b ((mul_eq_zero.1 ((hsmImpl b c x).symm.trans q)).resolve_left (pow_ne_zero _ z))
include subgroupInProof_5
theorem idealEqLog (m : x ∈ D.P) (z : x 0 ≠ 0) : (x 0)⁻¹ • x ∈ D.P := (subgroupInProof_5 σ D.tosubmoduleInProof_22).1 x m _ (inv_ne_zero z)
  (((m.2.2.1 0).and (σ.repIdentity_6 (x 0))).mono fun _ ⟨⟨q, a⟩, b⟩ => ⟨q⁻¹, by rw [b, a, Rat.cast_inv]⟩)
theorem generalPositionEqOne (sat : IsAlgClosedIntermediateField) (K : IntermediateField D.E σ.Q) [Countable K] : ∃ z ∈ D.P, GeneralPositionImpl D.I K z ∧ z 0 = 1 := by
  have := D.prime
  have : Countable (subringInProof_4 D.M K) := Cardinal.mk_le_aleph0_iff.1
    (cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  let N := {p : subringInProof_4 D.M K × ℕ // (map (algebraMap K σ.Q) p.1).IsHomogeneous p.2 ∧ map (algebraMap K σ.Q) p.1 ∉ D.I}
  have o : N := ⟨(X 0, 1), (isHomogeneous_X _ _).map _, by rw [map_X]; exact xNeZeroIsHomogeneousXNotMem⟩
  have := Nonempty.intro o
  obtain ⟨x, q⟩ := existsExistsSurjectiveNatSat sat (S := fun (p : N) x => x ∈ D.P ∧ ¬ aeval x (map (algebraMap K σ.Q) p.1.1) = 0)
    (fun p => (isNoetherianNoetherianMem D.tosubmoduleInProof_22 subalgebraMembership_21).depGt (valueEqZero_446 (aevalMemSubalgebra_2 subalgebraMembership_21 _)).negDotProduct) fun s => by
      obtain ⟨x, a, b⟩ := D.dense _ _ (IsHomogeneous.prod s _ _ fun p _ => p.2.1) fun c =>
        (Ideal.IsPrime.prod_mem_iff.1 c).elim fun p u => p.2.2 u.2
      rw [map_prod] at b
      exact ⟨x, fun p m => ⟨a, Finset.prod_ne_zero_iff.1 b p m⟩⟩
  have g : GeneralPositionImpl D.I K x := by
    rintro _ ⟨G, rfl⟩ e a b
    exact by_contra fun c => (q ⟨(G, e), a, c⟩).2 b
  exact ⟨_, idealEqLog subgroupInProof_5 (q o).1 g.evalIffFilter, g.smul (inv_ne_zero g.evalIffFilter), inv_mul_cancel₀ g.evalIffFilter⟩
theorem differentialEqAevalAeval (sat : IsAlgClosedIntermediateField) {W : Set σ.Q} (h : W.Countable) : ∃ (K : ℕ → IntermediateField D.E σ.Q) (z : ℕ → Fin (D.M + 1) → σ.Q),
    Monotone K ∧ W ⊆ K 0 ∧ ∀ n, NormalizedGenericZeroAt D.I K 0 n (z n) ∧ z n ∈ D.P := by
  have : Countable D.E := logLeFinrank (Set.countable_range _)
  choose g g1 g2 continuousLinearMapInProof using fun s : {s : Set σ.Q // s.Countable} => @generalPositionEqOne σ subgroupInProof_5 D sat (IntermediateField.adjoin D.E s.1) (logLeFinrank s.2)
  let V : ℕ → {s : Set σ.Q // s.Countable} := Nat.rec ⟨W, h⟩ fun _ s => ⟨s.1 ∪ Set.range (g s), s.2.union (Set.countable_range _)⟩
  exact ⟨fun n => IntermediateField.adjoin D.E (V n).1, fun n => g (V n), monotone_nat_of_le_succ fun n =>
    IntermediateField.adjoin.mono _ _ _ Set.subset_union_left, IntermediateField.subset_adjoin _ _, fun n =>
      ⟨⟨g2 _, (g1 _).2.1, continuousLinearMapInProof _, fun j => IntermediateField.subset_adjoin _ _ (.inr ⟨j, rfl⟩)⟩, g1 _⟩⟩
theorem rangeConditionImage {K : ℕ → IntermediateField D.E σ.Q} {n : ℕ} (h : NormalizedGenericZeroAt D.I K 0 n x) (m : x ∈ D.P) :
    ∃ c : σ.Q, c ≠ 0 ∧ NormalizedGenericZeroAt D.I K 0 n (c • eNNRealIdentity D.F x) ∧ c • eNNRealIdentity D.F x ∈ D.P := by
  have := D.prime
  obtain ⟨-, a, b⟩ := subgroupInProof_5 σ D.tosubmoduleInProof_22
  obtain ⟨t, G, b⟩ := b D.E D.differentiableOnGtEval
  have f : ∀ K : IntermediateField D.E σ.Q, ∀ j, D.F j ∈ subringMvPolynomial_2 _ K := fun K j => coeffIff_13.2 fun α => K.algebraMap_mem ⟨_, D.differentiableOnGtEval.1 j α⟩
  have g : GeneralPositionImpl D.I (K n) (eNNRealIdentity D.F x) := fun H u e v w => mvPolynomialEqAdjoin D.dim (two_pos.trans_le D.two) D.maps
    (fun i => ⟨(b i).1, fun j => ((b i).2 j).1⟩) (h.1 _ (bindMembership_7 u (f _)) _ (v.aeval _ a) ((aeval_bind₁ _ _ _).trans w))
  obtain ⟨c, p⟩ := D.adjoinLeSubmodule x m
  have c0 : c ≠ 0 := fun e => p.1 (by rw [e, zero_smul])
  have q := idealEqLog subgroupInProof_5 p (g.smul c0).evalIffFilter
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ c0, one_mul] at q
  exact ⟨_, inv_ne_zero g.evalIffFilter, ⟨g.smul (inv_ne_zero g.evalIffFilter), q.2.1, inv_mul_cancel₀ g.evalIffFilter, fun j =>
    mul_mem (inv_mem (aevalMemK (f _ 0) h.2.2.2)) (aevalMemK (f _ j) h.2.2.2)⟩, q⟩
end
end UniformBoundedness.addSubgroupInProof_2
