import P.TranscendenceValuations.DualDerivationBases.UncurryL
import P.TranscendenceValuations.ProjectiveEndomorphisms.DPosPull
import P.TranscendenceValuations.UltraproductPlaces.SubringMapsCondition
set_option autoImplicit false

namespace UniformBoundedness.ModelEmbZetaZetaData
open MvPolynomial IntermediateField Filter ValuationHeightToolkit FunctionFieldHeights
noncomputable section
variable {σ : UltrafilterTendstoAtTopRepData} {τ τ' : Type}

def matrixInProof_44 {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (a : τ → MvPolynomial τ' R) (x : τ' → L) : τ → L := fun j => aeval x (a j)
theorem matrixIdentity_71 {k L : Type} [Field k] [CommRing L] [Algebra k L] {a : τ → MvPolynomial τ' k} {d : ℕ} (h : ∀ j, (a j).IsHomogeneous d)
    (c : L) (x : τ' → L) : matrixInProof_44 a (c • x) = c ^ d • matrixInProof_44 a x := funext fun j => aevalIdentity_156 (h j) c x
theorem aevalIdentity_116 {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (a : τ → MvPolynomial τ' R) (x : τ' → L) (G : MvPolynomial τ R) :
    aeval (matrixInProof_44 a x) G = aeval x (bind₁ a G) := (aeval_bind₁ x a G).symm
theorem mvPolynomialIdentity_2 {k L : Type} [Field k] [CommRing L] [Algebra k L] {I : Ideal (MvPolynomial τ k)} (h : Hom I) {x : τ → L}
    (hx : ∀ G ∈ I, aeval x G = 0) (c : L) : ∀ G ∈ I, aeval (c • x) G = 0 := fun G g => by
  rw [← sum_homogeneousComponent G, map_sum]
  exact Finset.sum_eq_zero fun m _ => by rw [aevalIdentity_156 (homogeneousComponent_isHomogeneous m G), hx _ (h G g m), mul_zero]

def mulEqDiagonal (p : MvPolynomial τ σ.Q) (i : σ.I) : MvPolynomial τ AlgebraicClosureCarrier := ∑ α ∈ p.support, monomial α (σ.rep (p.coeff α) i)
def residueEqZero (x : τ → σ.Q) (i : σ.I) : τ → AlgebraicClosureCarrier := fun j => σ.rep (x j) i
theorem repEqCoeff_2 (p : MvPolynomial τ σ.Q) (α : τ →₀ ℕ) : ∀ᶠ i in σ.U, σ.rep (p.coeff α) i = (mulEqDiagonal p i).coeff α := by
  classical
  simp only [mulEqDiagonal, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · exact .of_forall fun _ => rfl
  · rw [notMem_support_iff.1 h]; exact σ.repEqZero_2
theorem isHomogeneousInProof_48 {p : MvPolynomial τ σ.Q} {d : ℕ} (h : p.IsHomogeneous d) (i : σ.I) : (mulEqDiagonal p i).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun _ a => isHomogeneous_monomial _ (by_contra fun n => mem_support_iff.1 a (h.coeff_eq_zero n))
theorem repEqAeval_2 (p : MvPolynomial τ σ.Q) (x : τ → σ.Q) : ∀ᶠ i in σ.U, σ.rep (aeval x p) i = aeval (residueEqZero x i) (mulEqDiagonal p i) := by
  have e : ∀ a : σ.Q, Germ.coeRingHom (σ.U : Filter σ.I) (σ.rep a) = a := σ.aIdentity_12
  refine (σ.repIdentity_5 (a := aeval x p) (f := ∑ α ∈ p.support, σ.rep (p.coeff α) * ∏ j ∈ α.support, σ.rep (x j) ^ α j) ?_).mono fun i h => ?_
  · change _ = Germ.coeRingHom (σ.U : Filter σ.I) _
    simp only [map_sum, map_mul, map_prod, map_pow, e]
    rw [aeval_def, eval₂_eq]; rfl
  · rw [h, mulEqDiagonal, map_sum]
    simp only [aeval_monomial, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply]; rfl
theorem matrixIdentity_1310 [Finite τ] (a : τ → MvPolynomial τ' σ.Q) (x : τ' → σ.Q) :
    ∀ᶠ i in σ.U, residueEqZero (matrixInProof_44 a x) i = matrixInProof_44 (fun j => mulEqDiagonal (a j) i) (residueEqZero x i) :=
  (eventually_all.2 fun j => repEqAeval_2 (a j) x).mono fun _ h => funext h
theorem repIdentity_19 [Finite τ] (c : σ.Q) (x : τ → σ.Q) : ∀ᶠ i in σ.U, residueEqZero (c • x) i = σ.rep c i • residueEqZero x i :=
  (eventually_all.2 fun j => σ.repIdentity c (x j)).mono fun _ h => funext h
theorem isHomogeneousInProof (D : submoduleInProof_22 σ) (j) : (D.F j).IsHomogeneous D.δ := fun α h => by_contra fun n => by
  obtain ⟨i, a, b⟩ := ((D.lim j α).and (σ.repIff ((D.F j).coeff α))).exists
  exact h (b.1 (a.trans (by_contra fun e => n (D.isHomogeneousInProof_7 i j e))))
theorem eventuallyAllEventuallyAllFiniteGt (D : submoduleInProof_22 σ) : ∀ᶠ i in σ.U, D.f i = fun j => mulEqDiagonal (D.F j) i := by
  refine (eventually_all.2 fun j => (eventually_all_finite (Finsupp.finite_of_degree_le D.δ)).2 fun α _ =>
    (D.lim j α).and (repEqCoeff_2 (D.F j) α)).mono fun i h => funext fun j => MvPolynomial.ext _ _ fun α => ?_
  by_cases e : α.degree = D.δ
  · exact (h j α e.le).1.symm.trans (h j α e.le).2
  · exact ((D.isHomogeneousInProof_7 i j).coeff_eq_zero e).trans ((isHomogeneousInProof_48 (isHomogeneousInProof D j) i).coeff_eq_zero e).symm
theorem filterUpwardsMatrixIdentityEq (D : submoduleInProof_22 σ) (x : Fin (D.M + 1) → σ.Q) : ∀ᶠ i in σ.U, residueEqZero (eNNRealIdentity D.F x) i = eNNRealIdentity (D.f i) (residueEqZero x i) := by
  filter_upwards [eventuallyAllEventuallyAllFiniteGt D, matrixIdentity_1310 D.F x] with i a b
  rw [a]; exact b
theorem existsEventuallyAllMono [Finite τ] (z : σ.I → τ → AlgebraicClosureCarrier) : ∃ x : τ → σ.Q, ∀ᶠ i in σ.U, residueEqZero x i = z i :=
  ⟨fun j => ((fun i => z i j : σ.I → AlgebraicClosureCarrier) : σ.Q), (eventually_all.2 fun j => σ.repIdentity_4 fun i => z i j).mono fun _ h => funext h⟩
theorem starIffHyperfilter [Finite τ] {Φ : σ.I → (τ → AlgebraicClosureCarrier) → Prop} (h : ∀ x : τ → σ.Q, ∀ᶠ i in σ.U, Φ i (residueEqZero x i)) : ∀ᶠ i in σ.U, ∀ z, Φ i z := by
  have : ∀ i, ∃ z, Φ i z → ∀ z', Φ i z' := fun i => by
    by_cases a : ∀ z', Φ i z'
    · exact ⟨0, fun _ => a⟩
    · obtain ⟨z, a⟩ := not_forall.1 a
      exact ⟨z, fun b => (a b).elim⟩
  choose z hz using this
  obtain ⟨x, hx⟩ := existsEventuallyAllMono z
  filter_upwards [h x, hx] with i a b
  exact hz i (b ▸ a)
theorem existsIsNoetherianNoetherian [Finite τ] (I : Ideal (MvPolynomial τ σ.Q)) :
    ∃ V : σ.I → Set (τ → AlgebraicClosureCarrier), ∀ x : τ → σ.Q, I ≤ colLeSpan σ.Q x ↔ ∀ᶠ i in σ.U, residueEqZero x i ∈ V i := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian I
  refine ⟨fun i => {z | ∀ g ∈ s, aeval z (mulEqDiagonal g i) = 0}, fun x => Submodule.span_le.trans
    (Iff.trans (forall₂_congr fun g _ => ?_) (eventually_all_finset s).symm)⟩
  have e : ∀ᶠ i in σ.U, aeval (residueEqZero x i) (mulEqDiagonal g i) = 0 ↔ aeval x g = 0 := by
    filter_upwards [repEqAeval_2 g x, σ.repIff (aeval x g)] with i a b
    rwa [← a]
  exact ⟨fun h => e.mono fun _ a => a.2 h, fun h => let ⟨_, a, b⟩ := (h.and e).exists; b.1 a⟩
theorem dataAt {k : Type} [Field k] (V : Set (τ' → k)) (f' : (τ' → k) → τ' → k) (f : (τ → k) → τ → k) (a : (τ' → k) → τ → k) {δ d : ℕ}
    (hf : ∀ (c : k) y, f (c • y) = c ^ δ • f y) (ha : ∀ (c : k) x, a (c • x) = c ^ d • a x)
    (h : ∀ z ∈ V, f' z ∈ V ∧ ∃ c : k, c ≠ 0 ∧ a (f' z) = c • f (a z)) {z} (hz : z ∈ V) {m n : ℕ} {c : k}
    (e : f'^[n] z = c • f'^[m] z) : ∃ c' : k, f^[n] (a z) = c' • f^[m] (a z) := by
  have l : ∀ n, f'^[n] z ∈ V ∧ ∃ c : k, c ≠ 0 ∧ a (f'^[n] z) = c • f^[n] (a z) := fun n => by
    induction n with
    | zero => exact ⟨hz, 1, one_ne_zero, (one_smul _ _).symm⟩
    | succ n ih =>
      obtain ⟨v, c, c0, e⟩ := ih
      obtain ⟨v', c', c1, e'⟩ := h _ v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨v', c' * c ^ δ, mul_ne_zero c1 (pow_ne_zero _ c0), by rw [e', e, hf, mul_smul]⟩
  obtain ⟨-, p, p0, hp⟩ := l n
  obtain ⟨-, q, -, hq⟩ := l m
  exact ⟨p⁻¹ * (c ^ d * q), by rw [mul_smul, mul_smul, ← hq, ← ha, ← e, hp, inv_smul_smul₀ p0]⟩
theorem aevalIdentityMapsLe (D : submoduleInProof_22 σ) {x : Fin (D.M + 1) → σ.Q} (h : D.I ≤ colLeSpan σ.Q x) : D.I ≤ colLeSpan σ.Q (eNNRealIdentity D.F x) := fun G g =>
  (aevalIdentity_116 D.F x G).trans (h (D.maps G g))
theorem matrixMembership_26 (D D' : submoduleInProof_22 σ) (a : Fin (D.M + 1) → subringInProof_4 D'.M σ.Q) {d : ℕ} (ha : ∀ j, (a j).IsHomogeneous d)
    (h : ∀ x : Fin (D'.M + 1) → σ.Q, D'.I ≤ colLeSpan σ.Q x → ∃ c : σ.Q, c ≠ 0 ∧ matrixInProof_44 a (eNNRealIdentity D'.F x) = c • eNNRealIdentity D.F (matrixInProof_44 a x)) {x} (hx : x ∈ D'.P)
    (h0 : matrixInProof_44 a x ≠ 0) (h1 : D.I ≤ colLeSpan σ.Q (matrixInProof_44 a x)) (h2 : ∀ j, SubmoduleMatrixCondition (matrixInProof_44 a x j)) : matrixInProof_44 a x ∈ D.P := by
  obtain ⟨V, hV⟩ := existsIsNoetherianNoetherian D'.I
  have E : ∀ᶠ i in σ.U, ∀ z ∈ V i, eNNRealIdentity (D'.f i) z ∈ V i ∧ ∃ c : AlgebraicClosureCarrier, c ≠ 0 ∧
      matrixInProof_44 (fun j => mulEqDiagonal (a j) i) (eNNRealIdentity (D'.f i) z) = c • eNNRealIdentity (D.f i) (matrixInProof_44 (fun j => mulEqDiagonal (a j) i) z) :=
    starIffHyperfilter fun x => Ultrafilter.eventually_imp.2 fun v => by
      have v := (hV x).2 v
      obtain ⟨c, c0, e⟩ := h x v
      filter_upwards [(hV _).1 (aevalIdentityMapsLe D' v), filterUpwardsMatrixIdentityEq D' x, matrixIdentity_1310 a (eNNRealIdentity D'.F x), matrixIdentity_1310 a x, filterUpwardsMatrixIdentityEq D (matrixInProof_44 a x),
        repIdentity_19 c (eNNRealIdentity D.F (matrixInProof_44 a x)), σ.repIff c] with i e1 e2 e3Impl e4 e5 e6 e7Impl
      rw [← e2, ← e3Impl, ← e4, ← e5]
      exact ⟨e1, _, fun z => c0 (e7Impl.1 z), by rw [e, e6]⟩
  refine ⟨h0, h1, h2, ?_⟩
  filter_upwards [E, (hV x).1 hx.2.1, hx.2.2.2, matrixIdentity_1310 a x] with i e1 e2 ⟨m, n, c, aevalEqZero, e3Impl⟩ e4
  obtain ⟨c', e⟩ := dataAt (V i) _ _ _ (matrixIdentity_71 (D.isHomogeneousInProof_7 i)) (matrixIdentity_71 fun j => isHomogeneousInProof_48 (ha j) i) e1 e2 e3Impl
  rw [← e4] at e
  exact ⟨m, n, c', aevalEqZero, e⟩

theorem monoMapRatCast (q : ℚ) : SubmoduleMatrixCondition (q : σ.Q) := (σ.repEqC q).mono fun _ h => ⟨q, by rwa [map_ratCast] at h⟩
theorem singleInProof_10 {a b : σ.Q} (h : SubmoduleMatrixCondition a) (h' : SubmoduleMatrixCondition b) : SubmoduleMatrixCondition (a + b) := by
  filter_upwards [h, h', σ.repIdentity_2 a b] with i ⟨p, e⟩ ⟨q, e'⟩ e2
  exact ⟨p + q, by rw [e2, e, e', Rat.cast_add]⟩
theorem filterUpwardsCastMul {a b : σ.Q} (h : SubmoduleMatrixCondition a) (h' : SubmoduleMatrixCondition b) : SubmoduleMatrixCondition (a * b) := by
  filter_upwards [h, h', σ.repIdentity a b] with i ⟨p, e⟩ ⟨q, e'⟩ e2
  exact ⟨p * q, by rw [e2, e, e', Rat.cast_mul]⟩
theorem filterUpwardsCastInv {a : σ.Q} (h : SubmoduleMatrixCondition a) : SubmoduleMatrixCondition a⁻¹ := by
  filter_upwards [h, σ.repIdentity_6 a] with i ⟨p, e⟩ e2
  exact ⟨p⁻¹, by rw [e2, e, Rat.cast_inv]⟩
theorem matrixMatrixMembership {a : σ.Q} (h : SubmoduleMatrixCondition a) : SubmoduleMatrixCondition (-a) := by simpa using filterUpwardsCastMul (monoMapRatCast (-1)) h
theorem matrixMatrixMembershipMem (D : submoduleInProof_22 σ) {x} (hx : x ∈ D.P) {c : σ.Q} (c0 : c ≠ 0) (r : SubmoduleMatrixCondition c) : c • x ∈ D.P := by
  have e : ∀ y : Fin (D.M + 1) → σ.Q, matrixInProof_44 (fun j => C c * X j) y = c • y := fun y => funext fun j => by simp [matrixInProof_44]
  have := matrixMembership_26 D D (fun j => C c * X j) (fun j => (isHomogeneous_X _ j).C_mul c) (fun y _ => ⟨c * (c ^ D.δ)⁻¹,
    mul_ne_zero c0 (inv_ne_zero (pow_ne_zero _ c0)), by
      rw [e, e, mul_smul]
      exact congrArg _ ((eq_inv_smul_iff₀ (pow_ne_zero _ c0)).2 (matrixIdentity_71 (isHomogeneousInProof D) c y).symm)⟩) hx
  rw [e] at this
  exact this (smul_ne_zero c0 hx.1) (mvPolynomialIdentity_2 D.hom hx.2.1 c) fun j => filterUpwardsCastMul r (hx.2.2.1 j)
theorem oneIdentity_197 (D : submoduleInProof_22 σ) {x} (hx : x ∈ D.P) {j} (h : x j ≠ 0) : (x j)⁻¹ • x ∈ D.P ∧ ((x j)⁻¹ • x) j = 1 :=
  ⟨matrixMatrixMembershipMem D hx (inv_ne_zero h) (filterUpwardsCastInv (hx.2.2.1 j)), inv_mul_cancel₀ h⟩
theorem affineHeightBound [Fintype τ] [Fintype τ'] (x : τ → AlgebraicClosureCarrier) (g : τ' → τ) : affineHeightImpl (x ∘ g) ≤ affineHeightImpl x :=
  (affineHeightEqLogHeight_2 (modularFormCard.gen x) fun i => ⟨x (g i), modularFormCard.genMembership x _⟩).trans_le
    (div_le_div_of_nonneg_right (Height.logHeight_comp_le g fun i => (⟨x i, modularFormCard.genMembership x i⟩ : (modularFormCard.gen x).F)) (Nat.cast_nonneg _))
theorem affineHeightBound_3 (B : ℝ) : {a : AlgebraicClosureCarrier | (∃ q : ℚ, a = q) ∧ affineHeightImpl ![1, a] ≤ B}.Finite := by_contra fun h => by
  let e := Set.Infinite.natEmbedding _ h
  obtain ⟨m, n, aevalEqZero, c, hc⟩ := EvenAevalIdentityValuationData.mDistinct_4 ⟨⊥, inferInstance⟩ (fun n => ![1, (e n).1])
    (fun n => Fin.forall_fin_two.2 ⟨one_mem _, by obtain ⟨q, hq⟩ := (e n).2.1; exact hq ▸ SubfieldClass.ratCast_mem _ q⟩)
    (fun n z => one_ne_zero (congrFun z 0)) B fun n => (e n).2.2
  have c1 : (1 : AlgebraicClosureCarrier) = c * 1 := congrFun hc 0
  have c2 : (e m).1 = c * (e n).1 := congrFun hc 1
  exact aevalEqZero (e.injective (Subtype.ext (by rw [c2, ← mul_one c, ← c1, one_mul])))

end
end UniformBoundedness.ModelEmbZetaZetaData
