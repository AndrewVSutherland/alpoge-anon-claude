import P.MixedShimuraVarieties.MixedLieSubalgebras.BallCondition2
import P.MixedShimuraVarieties.MixedLieSubalgebras.RedL
import P.MixedShimuraVarieties.DatumProducts.MapDomainModel
import P.MixedShimuraVarieties.MixedLieSubalgebras.FinrankIdentityIdealIdentity

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.matrixInProof_16
open PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData MixedShimura.T MvPolynomial Filter Topology Metric
open SiegelModularVarieties (IdealIndRenameBindData OpensDifferentiableAtToMulData)
open OptimalSubvarieties (mvPolynomialIdentity_2 baseVarInProof co)

theorem primrecGtEncode {κ : Type} {Q : MvPolynomial κ ℂ} {k : ℕ} (h : Q.IsHomogeneous k) {x y : κ → ℂ} (p : IdealIndRenameBindData x y) : eval x Q = 0 ↔ eval y Q = 0 := by
  obtain ⟨s, s0, rfl⟩ := p
  rw [mvPolynomialIdentity_2 h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]
section
variable {A κ : Type} (Y : Set A) (Θ : A → κ → ℂ) (δ : ℕ)
def ZsImpl (P : A → Prop) : Prop := ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ Q ∈ 𝒢, ∃ k ≤ δ, Q.IsHomogeneous k) ∧
  ∀ z ∈ Y, P z ↔ ∀ Q ∈ 𝒢, eval (Θ z) Q = 0
def IsOpenIsConnectedCondition (W : A → Prop) : Prop := ∃ (P : A → Prop) (ι : Type) (_ : Finite ι) (U : ι → A → Prop), ZsImpl Y Θ δ P ∧ (∀ k, ZsImpl Y Θ δ (U k)) ∧
  ∀ z ∈ Y, W z ↔ P z ∧ ∀ k, ¬ U k z
def addSubgroupInProof (φ : A → A) : Prop := ∃ G : κ → MvPolynomial κ ℂ, (∀ i, (G i).IsHomogeneous 1) ∧
  ∀ z ∈ Y, φ z ∈ Y ∧ IdealIndRenameBindData (Θ (φ z)) fun i => eval (Θ z) (G i)
variable {Y Θ δ} {P W : A → Prop} {φ : A → A} {z z' : A}
theorem ZsImpl.all {ι : Type} {P : ι → A → Prop} (h : ∀ i, ZsImpl Y Θ δ (P i)) : ZsImpl Y Θ δ fun z => ∀ i, P i z := by
  choose 𝒢 a b using h
  exact ⟨⋃ i, 𝒢 i, fun Q m => let ⟨i, u⟩ := Set.mem_iUnion.1 m; a i Q u, fun z m => ⟨fun u Q v =>
    let ⟨i, v⟩ := Set.mem_iUnion.1 v; (b i z m).1 (u i) Q v, fun u i => (b i z m).2 fun Q v => u Q (Set.mem_iUnion.2 ⟨i, v⟩)⟩⟩
theorem ZsImpl.congr (h : ZsImpl Y Θ δ P) (e : ∀ z ∈ Y, W z ↔ P z) : ZsImpl Y Θ δ W := h.imp fun _ u => ⟨u.1, fun z m => (e z m).trans (u.2 z m)⟩
theorem ZsImpl.evalIffAeval (h : ZsImpl Y Θ δ P) (m : z ∈ Y) (m' : z' ∈ Y) (p : IdealIndRenameBindData (Θ z) (Θ z')) : P z ↔ P z' :=
  let ⟨_, a, b⟩ := h
  (b z m).trans ((forall₂_congr fun Q v => let ⟨_, _, u⟩ := a Q v; primrecGtEncode u p).trans (b z' m').symm)
theorem ZsImpl.pull (h : ZsImpl Y Θ δ P) (l : addSubgroupInProof Y Θ φ) : ZsImpl Y Θ δ fun z => P (φ z) := by
  obtain ⟨⟨𝒢, a, b⟩, G, g, m⟩ := And.intro h l
  refine ⟨bind₁ G '' 𝒢, Set.forall_mem_image.2 fun Q v => (a Q v).imp fun k u => ⟨u.1, by simpa using! u.2.aeval G g⟩, fun z o =>
    (b _ (m z o).1).trans (Iff.trans (forall₂_congr fun Q v => ?_) Set.forall_mem_image.symm)⟩
  obtain ⟨k, -, u⟩ := a Q v
  rw [OptimalSubvarieties.evalIdentity_8]
  exact primrecGtEncode u (m z o).2
theorem ZsImpl.aevalEqRange (h : ZsImpl Y Θ δ P) : SiegelOptimalBounds.MvPolynomialEvalCondition_5 Y Θ Set.univ δ {z ∈ Y | P z} :=
  h.imp fun _ u => ⟨fun Q v => ⟨u.1 Q v, fun _ => trivial⟩, Set.ext fun z => and_congr_right (u.2 z)⟩
theorem ZsImpl.ev (h : ZsImpl Y Θ δ P) {x : ℂ → A} (o : OpensDifferentiableAtToMulData fun t => Θ (x t)) (m : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ Y) (n : ¬ P (x 0)) :
    ∀ᶠ t in 𝓝 0, ¬ P (x t) := by
  obtain ⟨𝒢, -, b⟩ := h
  obtain ⟨Q, v, u⟩ : ∃ Q ∈ 𝒢, eval (Θ (x 0)) Q ≠ 0 := by simpa [b _ (m 0 (mem_ball_self one_pos))] using n
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, (OptimalSubvarieties.N.analyticOnNhdGtEval o Q 0 (mem_ball_self one_pos)).continuousAt.eventually_ne u] with t t1 t2
  exact fun w => t2 ((b _ (m t t1)).1 w Q v)
theorem IsOpenIsConnectedCondition.evalIffAeval (h : IsOpenIsConnectedCondition Y Θ δ W) (m : z ∈ Y) (m' : z' ∈ Y) (p : IdealIndRenameBindData (Θ z) (Θ z')) : W z ↔ W z' :=
  let ⟨_, _, _, _, a, b, c⟩ := h
  (c z m).trans ((and_congr (a.evalIffAeval m m' p) (forall_congr' fun k => ((b k).evalIffAeval m m' p).not)).trans (c z' m').symm)
theorem IsOpenIsConnectedCondition.pull (h : IsOpenIsConnectedCondition Y Θ δ W) (l : addSubgroupInProof Y Θ φ) : IsOpenIsConnectedCondition Y Θ δ fun z => W (φ z) :=
  let ⟨_, ι, i, _, a, b, c⟩ := h
  ⟨_, ι, i, _, a.pull l, fun k => (b k).pull l, fun z m => c _ (l.choose_spec.2 z m).1⟩
variable {α β : Type} {u : A → α → ℂ} {v : A → β → ℂ} (n : ∀ z ∈ Y, u z ≠ 0 ∧ v z ≠ 0) {p p' : MvPolynomial α ℂ} {k : ℕ}
  (h : p.IsHomogeneous k) (h' : p'.IsHomogeneous k) (l : k < δ)
include n h h' l
theorem spanMembership_3 (j j' : β) : ZsImpl Y (fun z => evalEqSuccAbove (u z) (v z)) δ fun z => eval (u z) p * v z j = eval (u z) p' * v z j' := by
  refine ⟨Set.range fun i : α × β => rename (·, i.2) p * X (i.1, j) - rename (·, i.2) p' * X (i.1, j'), Set.forall_mem_range.2 fun i =>
    ⟨k + 1, l, (h.rename_isHomogeneous.mul (isHomogeneous_X _ _)).sub (h'.rename_isHomogeneous.mul (isHomogeneous_X _ _))⟩, fun z m => ?_⟩
  have e : ∀ i : α × β, eval (evalEqSuccAbove (u z) (v z)) (rename (·, i.2) p * X (i.1, j) - rename (·, i.2) p' * X (i.1, j')) =
      v z i.2 ^ k * u z i.1 * (eval (u z) p * v z j - eval (u z) p' * v z j') := fun i => by
    have y : evalEqSuccAbove (u z) (v z) ∘ (·, i.2) = v z i.2 • u z := funext fun _ => mul_comm _ _
    simp only [map_sub, map_mul, eval_X, eval_rename, y, mvPolynomialIdentity_2 h, mvPolynomialIdentity_2 h', evalEqSuccAbove]
    ring
  obtain ⟨⟨i, a⟩, i', b⟩ := And.intro (Function.ne_iff.1 (n z m).1) (Function.ne_iff.1 (n z m).2)
  simp only [Set.forall_mem_range, e]
  exact ⟨fun w i => by rw [w, sub_self, mul_zero], fun w => sub_eq_zero.1 ((mul_eq_zero.1 (w (i, i'))).resolve_left
    (mul_ne_zero (pow_ne_zero _ b) a))⟩
theorem evalIdentity_205 : ZsImpl Y (fun z => evalEqSuccAbove (u z) (v z)) δ fun z => eval (u z) p = eval (u z) p' :=
  (ZsImpl.all fun j => spanMembership_3 n h h' l j j).congr fun z m => ⟨fun w _ => by rw [w], fun w =>
    let ⟨j, b⟩ := Function.ne_iff.1 (n z m).2; mul_right_cancel₀ b (w j)⟩
end

variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} {𝒯}
theorem isHomogeneousMemAlgebraMap (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (M0 : 0 < M) (h2 : 2 ∣ M) (hb : B.D.Base M θ 𝒯) {γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r)} (i : baseVarInProof γ) {δ : memPts B.D.n}
    (d : δ ∈ B.D.subMembership 3) : addSubgroupInProof (B.X r) (intermediateFieldIdentity (co M) θ) (valuationStrictBound γ δ) := by
  obtain ⟨π, m, H⟩ := (OptimalSubvarieties.hFMembershipIdentity.basicInProof a.G a.l a.b).arithmeticActionDistinct_3 M0 h2 i
  obtain ⟨G, g1, g2⟩ := MixedShimura.M.natDegreeNeEval x hb (inv_mem (subMembershipLePow x.lv _ (one_dvd 3) d))
  refine ⟨fun k => C (SiegelModularVarieties.ex (m (k.1.1, π.symm k.1.2) / (4 * M))) * rename (((k.1.1, π.symm k.1.2), ·)) (G k.2),
    fun k => (g1 _).rename_isHomogeneous.C_mul _, fun z o => ⟨⟨OptimalSubvarieties.arithmeticActionMembership a.G a.l i o.1, mvPolynomialInProof_2.arithmeticActionMembership x.lv d o.2⟩, ?_⟩⟩
  obtain ⟨s, s0, e⟩ := H _ o.1
  obtain ⟨t, t0, e'⟩ := g2 _ (mvPolynomialInProof_2.arithmeticActionMembership x.lv d o.2)
  rw [mvPolynomialInProof_2.arithmeticActionIdentity_2] at e'
  refine ⟨t / s, div_ne_zero t0 s0, funext fun k => ?_⟩
  have e1 := e (k.1.1, π.symm k.1.2)
  have y : intermediateFieldIdentity (co M) θ z ∘ (((k.1.1, π.symm k.1.2), ·)) = co M z.1 (k.1.1, π.symm k.1.2) • θ z.2 := rfl
  simp only [Equiv.apply_symm_apply] at e1
  rw [map_mul, eval_C, eval_rename, y, mvPolynomialIdentity_2 (g1 _), congrFun e' k.2]
  change _ * (_ * (t * _)) = t / s * (co M (SiegelModularVarieties.arithmeticActionImpl γ.1 z.1) (k.1.1, k.1.2) * θ (arithmeticAction δ z.2) k.2)
  rw [e1]
  field_simp

theorem cardBound_12 (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (M0 : 0 < M) (h2 : 2 ∣ M) : ∃ G : Finset (SiegelModularVarieties.submoduleAddSubmonoid (g + r) × memPts B.D.n),
    G.card ≤ (Fintype.card (SiegelModularVarieties.toLexInProof g M)).factorial * (4 * M) ^ Fintype.card (OptimalSubvarieties.elimAddCases g r M) * (M ^ B.D.n) ^ B.D.n ∧ ∀ γ, baseVarInProof γ →
      ∀ δ ∈ B.D.subMembership 3, ∃ t ∈ G, baseVarInProof t.1 ∧ t.2 ∈ B.D.subMembership 3 ∧ t.1⁻¹ * γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M ∧ t.2⁻¹ * δ ∈ B.D.subMembership M := by
  classical
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨Γ, g1, g2⟩ := (OptimalSubvarieties.hFMembershipIdentity.basicInProof a.G a.l a.b).baseVarMemSubgroup (g := g) (r := r) M0 h2
  choose! ρ r1 r2 using fun (t : Fin B.D.n → Fin B.D.n → ZMod M) (h : ∃ γ ∈ B.D.subMembership 3, γ.1.map (Int.castRingHom (ZMod M)) = t) => h
  refine ⟨Γ ×ˢ Finset.univ.image ρ, (Finset.card_product _ _).trans_le (Nat.mul_le_mul g1 (Finset.card_image_le.trans (by simp))),
    fun γ i δ d => ?_⟩
  obtain ⟨γ', u1, primrecGtUnpair, wittVector⟩ := g2 γ i
  obtain ⟨δ', v0, v1, v2⟩ : ∃ δ' ∈ Finset.univ.image ρ, δ' ∈ B.D.subMembership 3 ∧
      δ'.1.map (Int.castRingHom (ZMod M)) = δ.1.map (Int.castRingHom (ZMod M)) :=
    ⟨_, Finset.mem_image_of_mem ρ (Finset.mem_univ _), r1 _ ⟨δ, d, rfl⟩, r2 _ ⟨δ, d, rfl⟩⟩
  refine ⟨(γ', δ'), Finset.mem_product.2 ⟨u1, v0⟩, primrecGtUnpair, v1, wittVector,
    ((x.lv _ M).1 _).2 ⟨(((x.lv _ 3).1 _).1 (mul_mem (inv_mem v1) d)).1, fun p q => ?_⟩⟩
  have : (δ'⁻¹ * δ).1.map (Int.castRingHom (ZMod M)) = (1 : FlipCondition B.D.n ℤ).map (Int.castRingHom (ZMod M)) := by
    rw [Units.val_mul, Matrix.map_mul, ← v2, ← Matrix.map_mul, δ'.inv_mul]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 (congrFun₂ this p q).symm
end MixedShimuraBounds.matrixInProof_16
