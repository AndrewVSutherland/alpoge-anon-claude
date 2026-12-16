import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPowerSeriesTop
import P.SpecialClosureComplexity.HilbertFunctionBounds.CoeNnnormLeToNNRealIffCoeLe
import P.SpecialClosureComplexity.HilbertFunctionBounds.ConstantZeroNumberField
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.SubalgebraSubmoduleMatrix
import P.PureShimuraBounds.ZariskiClosureBounds.ToIsTorsionFreeLead
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions
open Matrix PureShimura.PadicFrobenius SpecialClosureComplexity.expAevalIdentity CNeZeroMemConsTheory

theorem CNeZeroMemConsTheory.lead : TotalDegreeCondition_2 := fun _ _ _ subfieldInProof_4 z h =>
  ⟨_, Polynomial.leadingCoeff_ne_zero.2 subfieldInProof_4, cardLeSup subfieldInProof_4 z h _ (.inl rfl), cardLeSup subfieldInProof_4 z h _ (.inr rfl)⟩

theorem bindEqAdd : NumberFieldCardCondition_11 := fun κ κ' _ _ 𝓡 => (intermediateFieldEqZero_2 CNeZeroMemConsTheory.lead κ κ' 𝓡).elim fun c h => ⟨c + 1, fun x k X fd hX hx s => by
  obtain ⟨z, k', a, b, d, e, f⟩ := h x k X.exp fd (logHeightLeLog hX) hx s
  exact ⟨z, k', a, b, d.trans (Nat.mul_le_mul_right _ c.le_succ), fun i => ⟨(e i).1, (e i).2.mono (expBound_63 hX _ c)⟩, f⟩⟩

namespace TorFiniteLengthLeTheory
variable {n l c : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l) (μ : Fin l → ℤ) (w : List (Fin n × Fin c)) (J : Set (Fin n))
def derivMemW {A : Type} [CommRing A] (z : Fin c → A) : FlipCondition n A := (w.map fun p => ChevalleyGroups.x H p.1 (z p.2)).prod
def subalgebraInProof_9 : Set (MvPolynomial ((Fin n × Fin n) ⊕ Fin c) ℚ) := {f | ∃ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ ∧ f = derivMemW H w (fun r => MvPolynomial.X (.inr r)) i j ∨
  i ∈ J ∧ f = (derivMemW H w (fun r => MvPolynomial.X (.inr r)) * of fun i j => MvPolynomial.X (.inl (i, j)) : FlipCondition n (MvPolynomial _ ℚ)) i j}
theorem subalgebraIffMul (M : FlipCondition n ℂ) (z : Fin c → ℂ) : (∀ f ∈ subalgebraInProof_9 H μ w J, MvPolynomial.aeval (Sum.elim (fun q : _ × _ => M q.1 q.2) z) f = 0) ↔
    AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (derivMemW H w z) ∧ ∀ i ∈ J, ∀ j, (derivMemW H w z * M) i j = 0 := by
  let φ := (MvPolynomial.aeval (R := ℚ) (Sum.elim (fun q : _ × _ => M q.1 q.2) z)).toRingHom
  have a : φ.mapMatrix (derivMemW H w fun r => MvPolynomial.X (.inr r)) = derivMemW H w z := by
    rw [derivMemW, map_list_prod, List.map_map]
    exact congrArg _ (List.map_congr_left fun p _ => (ChevalleyGroups.mapMatrixIdentity_3 φ ((two_ne_zero' ℚ).isUnit.map (algebraMap ℚ _))
      _ _).trans (congrArg _ (MvPolynomial.aeval_X _ _)))
  have b : φ.mapMatrix (derivMemW H w (fun r => MvPolynomial.X (.inr r)) * of fun i j => MvPolynomial.X (.inl (i, j))) = derivMemW H w z * M := by
    rw [map_mul, a]
    exact congrArg _ (Matrix.ext fun i j => MvPolynomial.aeval_X _ _)
  rw [← b, ← a]
  refine ⟨fun h => ⟨fun i j k => h _ ⟨i, j, .inl ⟨k, rfl⟩⟩, fun i k j => h _ ⟨i, j, .inr ⟨k, rfl⟩⟩⟩, ?_⟩
  rintro ⟨h, h'⟩ _ ⟨i, j, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩
  exacts [h i j k, h' i k j]
theorem prodMemSubmodule (h : ∀ p ∈ w, H.wt p.1 ≠ 0) (A : Subring ℂ) (z : Fin c → ℂ) (m : ∀ i, z i ∈ A) : derivMemW H w z ∈ ChevalleyGroups.G H ⊤ A :=
  Submonoid.mem_sup_right (list_prod_mem fun _ k => by
    obtain ⟨p, k', rfl⟩ := List.mem_map.1 k
    exact Submonoid.subset_closure ⟨p.1, h p k', trivial, _, m _, rfl⟩)

theorem tor (R : ∀ i, H.wt i ≠ 0 → ∀ ν (u : ℂˣ) (a : ℂ), H.finrankEqSubmodule ν u * ChevalleyGroups.x H i a = ChevalleyGroups.x H i ((u ^ (H.wt i ⬝ᵥ ν) : ℂˣ) * a) * H.finrankEqSubmodule ν u)
    {t : FlipCondition n ℂ} (m : t ∈ ChevalleyGroups.T H ⊤) : (∃ d, (∀ i, d i ≠ 0) ∧ t = diagonal d) ∧ ∀ s : List (Fin n × ℂ), (∀ p ∈ s, H.wt p.1 ≠ 0) →
      ∃ s' : List (Fin n × ℂ), s'.length = s.length ∧ (∀ p ∈ s', H.wt p.1 ≠ 0) ∧
        (s.map fun p => ChevalleyGroups.x H p.1 p.2).prod * t = t * (s'.map fun p => ChevalleyGroups.x H p.1 p.2).prod := by
  have : (∃ d, (∀ i, d i ≠ 0) ∧ t = diagonal d) ∧ ∀ i a, H.wt i ≠ 0 → ∃ a', ChevalleyGroups.x H i a * t = t * ChevalleyGroups.x H i a' := by
    unfold ChevalleyGroups.T at m
    induction m using Submonoid.closure_induction with
    | mem g k =>
      obtain ⟨ν, u, -, -, rfl⟩ := k
      exact ⟨⟨_, fun i => Units.ne_zero _, rfl⟩, fun i a k => ⟨(u ^ (H.wt i ⬝ᵥ ν))⁻¹.1 * a, by rw [R i k, Units.mul_inv_cancel_left]⟩⟩
    | one => exact ⟨⟨1, fun _ => one_ne_zero, rfl⟩, fun i a _ => ⟨a, by rw [mul_one, one_mul]⟩⟩
    | mul g g' _ _ a b =>
      obtain ⟨⟨d, d0, e⟩, a⟩ := a
      obtain ⟨⟨d', hslInProof, e'⟩, b⟩ := b
      refine ⟨⟨_, fun i => mul_ne_zero (d0 i) (hslInProof i), by rw [e, e', diagonal_mul_diagonal]⟩, fun i x k => ?_⟩
      obtain ⟨x, a⟩ := a i x k
      obtain ⟨x, b⟩ := b i x k
      exact ⟨x, by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]⟩
  refine ⟨this.1, fun s h => ?_⟩
  induction s with
  | nil => exact ⟨[], rfl, h, by simp⟩
  | cons p s ih =>
    obtain ⟨s', a, b, e⟩ := ih fun q k => h q (List.mem_cons_of_mem _ k)
    obtain ⟨x, e'⟩ := this.2 p.1 p.2 (h p List.mem_cons_self)
    exact ⟨(p.1, x) :: s', congrArg (· + 1) a, List.forall_mem_cons.2 ⟨h p List.mem_cons_self, b⟩, by
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩
end TorFiniteLengthLeTheory

open TorFiniteLengthLeTheory in
theorem valuationIdentity_10 : NumberFieldValuationSubringCondition := fun s => by
  classical
  obtain ⟨c₀, -, submoduleInProof_59⟩ := ChevalleyGroups.Decompositions.subalgebraSubmoduleMatrix_2 _ _ s.H s.hH.1
  obtain ⟨c₁, -, pderivGt⟩ := ChevalleyGroups.genSubmodule _ _ s.H s.hH.1
  have ok : ∀ c, ChevalleyGroups.SubringLamCondition c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have R := (pderivGt ⊤ ℂ ⊤ (ok _)).2
  obtain ⟨c₂, pj⟩ := proj CNeZeroMemConsTheory.lead (fun L _ _ => existsCountableFinBasis) (Fin 2) (Fin s.s.N)
  choose c hc using fun (w : List (Fin s.s.N × Fin c₀)) J => intermediateFieldEqZero_2 CNeZeroMemConsTheory.lead _ _ (subalgebraInProof_9 s.H s.μ w J)
  refine ⟨(c₂ + 1) * ((List.finite_length_le _ c₀).toFinset ×ˢ Finset.univ).sup c.uncurry + 1, c₀, fun k X L Λ q m fd hX hL g f e => ?_⟩
  obtain ⟨M, m1, prodEqMul, maxLeMaxRightMap⟩ := pj k _ L fd (logHeightLeLog hX) hL g
  obtain ⟨u, u1, primrecGtUnpair, t, wittVector, u4⟩ := submoduleInProof_59 ⊤ ℂ ⊤ 1 trivial (ok _) 0 q m (by rwa [ChevalleyGroups.singleIdentity_10, ChevalleyGroups.singleIdentity_10, one_mul, mul_one])
  obtain ⟨⟨d, d0, rfl⟩, T⟩ := tor s.H (fun i k => (R.2 i k).2.2.1) wittVector
  obtain ⟨u', v1, v2, v3⟩ := T u fun p k => (primrecGtUnpair p k).1
  obtain ⟨w, z, rfl⟩ := comapDistinct u' (v1.trans_le u1)
  rw [v3, List.map_map] at u4
  rw [List.length_map] at v1
  have finsuppStrictBound : ∀ p ∈ w, s.H.wt p.1 ≠ 0 := fun p k => v2 _ (List.mem_map_of_mem k)
  have existsCastSubmatrix : ∀ a, a ∈ continuousLinearMapProj_3 s Λ ↔ a ∈ Submodule.pi {i | s.H.wt i ∉ Λ} fun _ => (⊥ : Submodule ℂ ℂ) := fun a =>
    forall_congr' fun i => not_imp_comm
  obtain ⟨b, k', k1Impl, k2Impl, k3, k4, k5⟩ := hc w {i | s.H.wt i ∉ Λ} (fun q => M q.1 q.2) k _ fd
    ((logHeightLeLog hX).trans (le_self_pow₀ (by linarith [logHeightLeLog hX]) c₂.succ_ne_zero)) (fun q => m1 _ _) ⟨z, (subalgebraIffMul _ _ _ _ _ _).2
      ⟨fun i j h => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans ((congrFun₂ u4 i j).symm.trans (f i j h)))).resolve_left (d0 i),
        fun i h j => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans (by
          rw [← mul_assoc, show diagonal d * derivMemW s.H w z = q from u4.symm]
          exact (existsCastSubmatrix _).1 ((e fun r => M r j).2 fun l => funext fun r => congrFun₂ (prodEqMul l) r j) i h))).resolve_left (d0 i)⟩⟩
  rw [subalgebraIffMul] at k5
  have cl := Finset.le_sup (f := c.uncurry) (Finset.mk_mem_product ((List.finite_length_le _ c₀).mem_toFinset.2 (v1.trans_le u1))
    (Finset.mem_univ {i | s.H.wt i ∉ Λ}))
  have bkImpl : ∀ v, (∀ l, L l *ᵥ v = 0) → derivMemW s.H w b *ᵥ v ∈ continuousLinearMapProj_3 s Λ := fun v h => (existsCastSubmatrix _).2 fun i a => by
    rw [← maxLeMaxRightMap v h, mulVec_mulVec]
    exact (Submodule.mem_bot ℂ).2 (Finset.sum_eq_zero (s := .univ) fun j _ => mul_eq_zero_of_left (k5.2 i a j) (v j))
  refine ⟨k', b, k1Impl, k2Impl, k3.trans (Nat.mul_le_mul_right _ (cl.trans ((Nat.le_mul_of_pos_left _ c₂.succ_pos).trans (Nat.le_succ _)))),
    fun i => ⟨(k4 i).1, addSubgroupInProof_12.mono (addSubgroupInProof_12.up (logHeightLeLog hX) (Nat.mul_le_mul_left _ cl) (by rw [pow_mul]; exact (k4 i).2)) (expBound_63 hX _ _)⟩,
    _, prodMemSubmodule _ w finsuppStrictBound _ b fun i => Subring.subset_closure ⟨i, rfl⟩, k5.1, fun v => ⟨fun h => (e v).1 ((existsCastSubmatrix _).2 (wMembership_12 (R.1 q m).1.1
      (R.1 _ (prodMemSubmodule _ w finsuppStrictBound ⊤ b fun _ => trivial)).1.1 _ (fun v a => (existsCastSubmatrix _).1 (bkImpl v ((e v).1 ((existsCastSubmatrix _).2 a)))) v ((existsCastSubmatrix _).1 h))), bkImpl v⟩⟩
end PureShimura.PowerSeriesExpansions
