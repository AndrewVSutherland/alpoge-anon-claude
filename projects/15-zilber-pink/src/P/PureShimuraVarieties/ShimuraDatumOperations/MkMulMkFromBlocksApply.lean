import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight

set_option autoImplicit false
noncomputable section
namespace PureShimura.RelAevalAllRelData
open Matrix PureShimura.L
variable {n n' : ℕ} {R : Type} [CommRing R]

abbrev eeImpl (n n' : ℕ) : Fin n ⊕ Fin n' ≃ Fin (n + n') := finSumFinEquiv
variable (R) in
def bkImpl : (FlipCondition n R × FlipCondition n' R) →ₐ[R] FlipCondition (n + n') R := (reindexAlgEquiv R R (eeImpl n n')).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
def elimBound_2 {α : Type} (x : Fin n → α) (x' : Fin n' → α) : Fin (n + n') → α := Sum.elim x x' ∘ (eeImpl n n').symm
theorem reindexIdentity (p : FlipCondition n R × FlipCondition n' R) : bkImpl R p = reindex (eeImpl n n') (eeImpl n n') (fromBlocks p.1 0 0 p.2) := rfl
theorem fromBlocksIdentity_9 (p : FlipCondition n R × FlipCondition n' R) (a b) : bkImpl R p (eeImpl n n' a) (eeImpl n n' b) = fromBlocks p.1 0 0 p.2 a b := by
  simp only [reindexIdentity, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
section
variable {α β : Type} (x y : Fin n → α) (x' y' : Fin n' → α)
theorem elimBoundEqElim (a) : elimBound_2 x x' (eeImpl n n' a) = Sum.elim x x' a := by simp only [elimBound_2, Function.comp_apply, Equiv.symm_apply_apply]
theorem uEqV_4 {u v : Fin (n + n') → α} (h : ∀ a, u (eeImpl n n' (.inl a)) = v (eeImpl n n' (.inl a)))
    (h' : ∀ a, u (eeImpl n n' (.inr a)) = v (eeImpl n n' (.inr a))) : u = v := funext fun i => by
  obtain ⟨a | a, rfl⟩ := (eeImpl n n').surjective i
  exacts [h a, h' a]
theorem uEqElimBound (u : Fin (n + n') → α) : ∃ x x', u = elimBound_2 x x' :=
  ⟨fun a => u (eeImpl n n' (.inl a)), fun a => u (eeImpl n n' (.inr a)), uEqV_4 (fun _ => by rw [elimBoundEqElim]; rfl) fun _ => by rw [elimBoundEqElim]; rfl⟩
theorem elimBoundIff_2 : elimBound_2 x x' = elimBound_2 y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨funext fun a => by simpa only [elimBoundEqElim, Sum.elim_inl] using congrFun h (eeImpl n n' (.inl a)),
    funext fun a => by simpa only [elimBoundEqElim, Sum.elim_inr] using congrFun h (eeImpl n n' (.inr a))⟩, fun h => by rw [h.1, h.2]⟩
theorem elimBoundIdentity_5 (f : α → β) : (fun i => f (elimBound_2 x x' i)) = elimBound_2 (fun i => f (x i)) fun i => f (x' i) :=
  uEqV_4 (fun _ => by simp only [elimBoundEqElim, Sum.elim_inl]) fun _ => by simp only [elimBoundEqElim, Sum.elim_inr]
end
variable (R) in
def toFunElimBound : (MatrixMvPolynomialCondition n R × MatrixMvPolynomialCondition n' R) →ₗ[R] MatrixMvPolynomialCondition (n + n') R where
  toFun p := elimBound_2 p.1 p.2
  map_add' _ _ := uEqV_4 (fun _ => by simp only [Pi.add_apply, elimBoundEqElim]; rfl) fun _ => by simp only [Pi.add_apply, elimBoundEqElim]; rfl
  map_smul' c p := (elimBoundIdentity_5 p.1 p.2 (c • ·)).symm
variable (x y : MatrixMvPolynomialCondition n R) (x' y' : MatrixMvPolynomialCondition n' R) (p : FlipCondition n R × FlipCondition n' R)
theorem elimBoundEqZero : elimBound_2 (0 : MatrixMvPolynomialCondition n R) (0 : MatrixMvPolynomialCondition n' R) = 0 := (toFunElimBound R).map_zero
theorem elimBoundIdentity_4 : elimBound_2 x x' - elimBound_2 y y' = elimBound_2 (x - y) (x' - y') := ((toFunElimBound R).map_sub (x, x') (y, y')).symm
theorem elimBoundEqAdd : elimBound_2 x x' ⬝ᵥ elimBound_2 y y' = x ⬝ᵥ y + x' ⬝ᵥ y' := by
  simp only [dotProduct, ← (eeImpl n n').sum_comp, elimBoundEqElim, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
theorem elimBoundIdentity_3 : bkImpl R p *ᵥ elimBound_2 x x' = elimBound_2 (p.1 *ᵥ x) (p.2 *ᵥ x') := by
  refine uEqV_4 (fun a => ?_) fun a => ?_ <;>
    simp only [mulVec, dotProduct, ← (eeImpl n n').sum_comp, elimBoundEqElim, fromBlocksIdentity_9, Fintype.sum_sum_type] <;> simp [mulVec, dotProduct]
theorem injectiveInProof_143 : Function.Injective (bkImpl R (n := n) (n' := n')) := fun p q h =>
  let e := fromBlocks_inj.1 ((reindex (eeImpl n n') (eeImpl n n')).injective h); Prod.ext e.1 e.2.2.2
theorem detIdentity_19 : (bkImpl R p).det = p.1.det * p.2.det := by rw [reindexIdentity, det_reindex_self, det_fromBlocks_zero₂₁]
theorem traceIdentity_81 : (bkImpl R p).trace = p.1.trace + p.2.trace := by
  simp only [trace, diag, ← (eeImpl n n').sum_comp, fromBlocksIdentity_9, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]
theorem matrixMapSubEq {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (bkImpl R p).map f = bkImpl S (p.1.map f, p.2.map f) := by
  rw [reindexIdentity, reindexIdentity, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
theorem mulEqAdd_29 (M : Fin n → FlipCondition n R) (M' : Fin n' → FlipCondition n' R) :
    ∑ k, elimBound_2 x x' k • elimBound_2 (fun a => bkImpl R (M a, 0)) (fun b => bkImpl R (0, M' b)) k = bkImpl R (∑ a, x a • M a, ∑ b, x' b • M' b) := by
  simp only [← (eeImpl n n').sum_comp, elimBoundEqElim, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← map_smul, ← map_sum, ← map_add]
  exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))
theorem elimBoundIdentity_28 (j) : (fun k => bkImpl R p k (eeImpl n n' j)) =
    elimBound_2 (fun a => fromBlocks p.1 0 0 p.2 (.inl a) j) fun b => fromBlocks p.1 0 0 p.2 (.inr b) j :=
  uEqV_4 (fun _ => by rw [fromBlocksIdentity_9, elimBoundEqElim]; rfl) fun _ => by rw [fromBlocksIdentity_9, elimBoundEqElim]; rfl
theorem gIdentity_21 {g : FlipCondition (n + n') R} (h : g * bkImpl R (1, 0) = bkImpl R (1, 0) * g) : ∃ p, g = bkImpl R p := by
  obtain ⟨G, rfl⟩ := (reindexAlgEquiv R R (eeImpl n n')).surjective g
  have e : G * fromBlocks 1 0 0 0 = fromBlocks 1 0 0 0 * G :=
    (reindexAlgEquiv R R (eeImpl n n')).injective (by rw [map_mul, map_mul]; exact h)
  rw [← fromBlocks_toBlocks G] at e ⊢
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_inj] at e
  exact ⟨(G.toBlocks₁₁, G.toBlocks₂₂), by rw [← e.2.1, e.2.2.1]; rfl⟩
theorem posDefIff_3 (p : FlipCondition n ℝ × FlipCondition n' ℝ) : (bkImpl ℝ p).PosDef ↔ p.1.PosDef ∧ p.2.PosDef := by
  have t : (bkImpl ℝ p)ᴴ = bkImpl ℝ (p.1ᴴ, p.2ᴴ) := by
    rw [reindexIdentity, reindexIdentity, conjTranspose_reindex, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero]
  simp only [posDef_iff_dotProduct_mulVec, IsHermitian, t, injectiveInProof_143.eq_iff, Prod.ext_iff, star_trivial]
  refine ⟨fun h => ⟨⟨h.1.1, fun v e => ?_⟩, h.1.2, fun v e => ?_⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, fun u e => ?_⟩⟩
  · simpa [elimBoundIdentity_3, elimBoundEqAdd] using h.2 (x := elimBound_2 v 0) fun z => e ((elimBoundIff_2 _ _ _ _).1 (z.trans elimBoundEqZero.symm)).1
  · simpa [elimBoundIdentity_3, elimBoundEqAdd] using h.2 (x := elimBound_2 0 v) fun z => e ((elimBoundIff_2 _ _ _ _).1 (z.trans elimBoundEqZero.symm)).2
  · obtain ⟨v, w, rfl⟩ := uEqElimBound u
    rw [elimBoundIdentity_3, elimBoundEqAdd]
    by_cases a : v = 0
    · rw [a, zero_dotProduct, zero_add]; exact h.2.2 fun b => e (by rw [a, b, elimBoundEqZero])
    by_cases b : w = 0
    · rw [b, zero_dotProduct, add_zero]; exact h.1.2 a
    exact add_pos (h.1.2 a) (h.2.2 b)

def lieInProof_7 (L : LieLattice n) (L' : LieLattice n') : LieLattice (n + n') where
  c := elimBound_2 (fun a => bkImpl ℤ (L.c a, 0)) fun b => bkImpl ℤ (0, L'.c b)
  alt i j k := by
    obtain ⟨i, rfl⟩ := (eeImpl n n').surjective i
    obtain ⟨j, rfl⟩ := (eeImpl n n').surjective j
    obtain ⟨k, rfl⟩ := (eeImpl n n').surjective k
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
      simp only [elimBoundEqElim, Sum.elim_inl, Sum.elim_inr, fromBlocksIdentity_9] <;> first | exact L.alt i j k | exact L'.alt i j k | rfl
  jac i j := by
    obtain ⟨i, rfl⟩ := (eeImpl n n').surjective i
    obtain ⟨j, rfl⟩ := (eeImpl n n').surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [elimBoundEqElim, Sum.elim_inl, Sum.elim_inr, fun p j k => congrFun (elimBoundIdentity_28 (R := ℤ) (n := n) (n' := n') p j) k, mulEqAdd_29,
        ← map_mul, ← map_sub] <;> exact congrArg _ (Prod.ext (by simp [L.jac]) (by simp [L'.jac]))
variable {L : LieLattice n} {L' : LieLattice n'}
theorem elimBoundIdentity_6 : ad (lieInProof_7 L L') R (elimBound_2 x x') = bkImpl R (ad L R x, ad L' R x') := by
  rw [ad, ad, ad, ← mulEqAdd_29]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ((congrFun (elimBoundIdentity_5 _ _ fun A : FlipCondition (n + n') ℤ => A.map (Int.cast : ℤ → R)) k).trans ?_)
  simp only [matrixMapSubEq _ _ (Int.cast_zero (R := R)), Matrix.map_zero _ (Int.cast_zero (R := R))]
theorem lieIdentity_7 : isKillingDistinct (lieInProof_7 L L') R = bkImpl R (isKillingDistinct L R, isKillingDistinct L' R) := mvPolynomialIdentity_4 fun u v => by
  obtain ⟨a, a', rfl⟩ := uEqElimBound u
  obtain ⟨b, b', rfl⟩ := uEqElimBound v
  rw [traceIdentity, elimBoundIdentity_3, elimBoundEqAdd, traceIdentity, traceIdentity, elimBoundIdentity_6, elimBoundIdentity_6, ← map_mul, traceIdentity_81]
  rfl
theorem elimBoundIffPts (x : MatrixMvPolynomialCondition n ℝ) (x' : MatrixMvPolynomialCondition n' ℝ) : elimBound_2 x x' ∈ pts (lieInProof_7 L L') ↔ x ∈ pts L ∧ x' ∈ pts L' := by
  simp only [pts, Set.mem_ofPred_eq]
  rw [elimBoundIdentity_6, lieIdentity_7, ← map_one (bkImpl ℝ), ← map_pow, ← map_pow, ← map_smul, ← map_add, ← map_mul, ← map_neg, ← map_neg,
    injectiveInProof_143.eq_iff, posDefIff_3, Prod.ext_iff]
  exact and_and_and_comm

def sumInProof (D D' : Dt) : Dt := ⟨D.n + D'.n, lieInProof_7 D.L D'.L, elimBound_2 D.y₀ D'.y₀, (elimBoundIffPts _ _).2 ⟨D.mem, D'.mem⟩⟩
variable {D D' : Dt}
theorem elimBoundIff (x : MatrixMvPolynomialCondition D.n ℝ) (x' : MatrixMvPolynomialCondition D'.n ℝ) : elimBound_2 x x' ∈ (sumInProof D D').X ↔ x ∈ D.X ∧ x' ∈ D'.X := by
  have m := fun D : Dt => (mem_connectedComponentIn D.mem : D.y₀ ∈ D.X)
  have c := fun D : Dt => (isPreconnected_connectedComponentIn : IsPreconnected D.X)
  have k : ∀ (F : Dt) (f : Fin F.n → Fin D.n ⊕ Fin D'.n), Sum.elim D.y₀ D'.y₀ ∘ f = F.y₀ →
      (∀ a ∈ pts D.L, ∀ b ∈ pts D'.L, Sum.elim a b ∘ f ∈ pts F.L) → elimBound_2 x x' ∈ (sumInProof D D').X → Sum.elim x x' ∘ f ∈ F.X :=
    fun F f e s h => ((c (sumInProof D D')).image (fun u : MatrixMvPolynomialCondition (D.n + D'.n) ℝ => fun a => u (eeImpl _ _ (f a)))
      (continuous_pi fun a => continuous_apply _).continuousOn).subset_connectedComponentIn
      ⟨_, m _, (funext fun a => elimBoundEqElim _ _ (f a)).trans e⟩ (by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨a, b, rfl⟩ := uEqElimBound (n := D.n) (n' := D'.n) u
        have := (elimBoundIffPts a b).1 (TorCondition.xMemPts hu)
        simp only [elimBoundEqElim]
        exact s a this.1 b this.2) ⟨_, h, funext fun a => elimBoundEqElim _ _ (f a)⟩
  refine ⟨fun h => ⟨k D .inl rfl (fun _ a _ _ => a) h, k D' .inr rfl (fun _ _ _ b => b) h⟩, fun h => ?_⟩
  exact (((c D).prod (c D')).image (toFunElimBound ℝ) (toFunElimBound ℝ).continuous_of_finiteDimensional.continuousOn).subset_connectedComponentIn
    ⟨(D.y₀, D'.y₀), ⟨m D, m D'⟩, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact (elimBoundIffPts _ _).2 ⟨TorCondition.xMemPts hu.1, TorCondition.xMemPts hu.2⟩) ⟨(x, x'), h, rfl⟩
theorem elimIff_13 (D D' : Dt) : ∃ (E : Dt) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n),
    (∀ (R : Type) [CommRing R] x x', ad E.L R (Sum.elim x x' ∘ e.symm) =
      reindex e e (fromBlocks (ad D.L R x) 0 0 (ad D'.L R x'))) ∧
    ∀ x x', Sum.elim x x' ∘ e.symm ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X :=
  ⟨sumInProof D D', eeImpl _ _, fun _ _ x x' => elimBoundIdentity_6 x x', elimBoundIff⟩

def evalEqZero (γ : memPts n) (δ : memPts n') : memPts (n + n') := ⟨bkImpl ℤ (γ.1, δ.1), bkImpl ℤ (γ⁻¹.1, δ⁻¹.1),
  by rw [← map_mul, Prod.mk_mul_mk, γ.mul_inv, δ.mul_inv]; exact map_one (bkImpl ℤ),
  by rw [← map_mul, Prod.mk_mul_mk, γ.inv_mul, δ.inv_mul]; exact map_one (bkImpl ℤ)⟩
theorem castInProof_6 (γ : memPts n) (δ : memPts n') : (evalEqZero γ δ).1.map (Int.cast : ℤ → R) =
    bkImpl R (γ.1.map (Int.cast : ℤ → R), δ.1.map (Int.cast : ℤ → R)) := matrixMapSubEq _ _ Int.cast_zero
theorem arithmeticActionEqElimBound (γ : memPts n) (δ : memPts n') (x : MatrixMvPolynomialCondition n ℝ) (x' : MatrixMvPolynomialCondition n' ℝ) : arithmeticAction (evalEqZero γ δ) (elimBound_2 x x') = elimBound_2 (arithmeticAction γ x) (arithmeticAction δ x') := by
  rw [arithmeticAction, castInProof_6, elimBoundIdentity_3]; rfl
theorem expSymIff_5 (M : ℕ) (γ : memPts n) (δ : memPts n') : expSym M (evalEqZero γ δ).1 1 ↔ expSym M γ.1 1 ∧ expSym M δ.1 1 := by
  have e : (evalEqZero γ δ).1 - 1 = bkImpl ℤ (γ.1 - 1, δ.1 - 1) := by
    rw [← map_one (bkImpl ℤ)]; exact (map_sub (bkImpl ℤ) (γ.1, δ.1) 1).symm
  simp only [expSym, e, (eeImpl n n').surjective.forall, fromBlocksIdentity_9, Sum.forall, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, dvd_zero, implies_true, and_true, true_and]
theorem iffElimBoundMapMul (γ : memPts D.n) (δ : memPts D'.n) :
    ArithmeticActionCondition_2 (sumInProof D D').L (sumInProof D D').y₀ (evalEqZero γ δ) ↔ ArithmeticActionCondition_2 D.L D.y₀ γ ∧ ArithmeticActionCondition_2 D'.L D'.y₀ δ := by
  have m := fun D : Dt => (mem_connectedComponentIn D.mem : D.y₀ ∈ D.X)
  have k : ∀ a b, bkImpl ℤ (γ.1, δ.1) * ad (lieInProof_7 D.L D'.L) ℤ (elimBound_2 a b) = ad (lieInProof_7 D.L D'.L) ℤ (bkImpl ℤ (γ.1, δ.1) *ᵥ elimBound_2 a b) * bkImpl ℤ (γ.1, δ.1) ↔
      γ.1 * ad D.L ℤ a = ad D.L ℤ (γ.1 *ᵥ a) * γ.1 ∧ δ.1 * ad D'.L ℤ b = ad D'.L ℤ (δ.1 *ᵥ b) * δ.1 := fun a b => by
    rw [elimBoundIdentity_3, elimBoundIdentity_6, elimBoundIdentity_6, ← map_mul, ← map_mul, injectiveInProof_143.eq_iff, Prod.ext_iff]; rfl
  have i : ∀ a b, elimBound_2 a b ∈ arithmeticAction (evalEqZero γ δ) '' (sumInProof D D').X ↔ a ∈ arithmeticAction γ '' D.X ∧ b ∈ arithmeticAction δ '' D'.X := fun a b => by
    constructor
    · rintro ⟨u, hu, e⟩
      obtain ⟨v, w, rfl⟩ := uEqElimBound (n := D.n) (n' := D'.n) u
      rw [arithmeticActionEqElimBound, elimBoundIff_2] at e
      exact ⟨⟨v, ((elimBoundIff v w).1 hu).1, e.1⟩, w, ((elimBoundIff v w).1 hu).2, e.2⟩
    · rintro ⟨⟨v, hvImpl, rfl⟩, w, hw, rfl⟩
      exact ⟨elimBound_2 v w, (elimBoundIff v w).2 ⟨hvImpl, hw⟩, arithmeticActionEqElimBound γ δ v w⟩
  refine ⟨fun h => ?_, fun h => ⟨fun u => ?_, Set.ext fun u => ?_⟩⟩
  · have j := fun a b => ((i a b).symm.trans (Set.ext_iff.1 h.2 _)).trans (elimBoundIff a b)
    have j0Impl := (j _ _).2 ⟨m D, m D'⟩
    exact ⟨⟨fun a => ((k a 0).1 (h.1 _)).1, Set.ext fun a => ⟨fun s => ((j a _).1 ⟨s, j0Impl.2⟩).1, fun s => ((j a _).2 ⟨s, m D'⟩).1⟩⟩,
      fun b => ((k 0 b).1 (h.1 _)).2, Set.ext fun b => ⟨fun s => ((j _ b).1 ⟨j0Impl.1, s⟩).2, fun s => ((j _ b).2 ⟨m D, s⟩).2⟩⟩
  · obtain ⟨a, b, rfl⟩ := uEqElimBound (n := D.n) (n' := D'.n) u
    exact (k a b).2 ⟨h.1.1 a, h.2.1 b⟩
  · obtain ⟨a, b, rfl⟩ := uEqElimBound (n := D.n) (n' := D'.n) u
    exact ((i a b).trans (and_congr (Set.ext_iff.1 h.1.2 a) (Set.ext_iff.1 h.2.2 b))).trans (elimBoundIff a b).symm
theorem mulIdentity_748 {J : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L) {ε g g' : FlipCondition n ℤ} (id : ε * ε = ε)
    (hε : ∀ x, ad L ℤ (ε *ᵥ x) = ε * ad L ℤ x ∧ ad L ℤ (ε *ᵥ x) = ad L ℤ x * ε) (hg : MvPolynomialIsHomogeneousCondition L g) (e : g * g' = 1) (c : expSym 3 g 1) :
    g * ε = ε * g := by
  have e' := mul_eq_one_comm.1 e
  have inj : ∀ u v, ad L ℤ u = ad L ℤ v → u = v := fun u v h => by
    have k : ∀ u, ad L ℚ (zeroLocusGt u) = (ad L ℤ u).map (Int.cast : ℤ → ℚ) := fun u => by
      ext i j; simp only [ad, zeroLocusGt, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
    exact funext fun i => Int.cast_injective (α := ℚ) (congrFun (injectiveLieAlgebra hJImpl (a₁ := zeroLocusGt u) (a₂ := zeroLocusGt v) (by rw [k, k, h])) i)
  have h1 : ∀ x, ad L ℤ ((g * ε * g') *ᵥ x) = ad L ℤ x * (g * ε * g') := fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hg.singleIdentity_3 e, (hε _).2, (hg.fderivIdentity e).singleIdentity_3 e']
    simp only [← mul_assoc, e, one_mul]
  have id' : g * ε * g' * (g * ε * g') = g * ε * g' := by
    rw [mul_assoc (g * ε), ← mul_assoc g', ← mul_assoc g', e', one_mul, ← mul_assoc, mul_assoc g, id]
  choose a ha using c
  have eg : g = 1 + (3 : ℤ) • Matrix.of a := sub_eq_iff_eq_add'.1 (Matrix.ext ha)
  have d3 : g * ε * g' - ε = (3 : ℤ) • ((Matrix.of a * ε - ε * Matrix.of a) * g') := by
    rw [← smul_mul_assoc, show (3 : ℤ) • (Matrix.of a * ε - ε * Matrix.of a) = g * ε - ε * g by rw [eg]; noncomm_ring,
      sub_mul, mul_assoc ε, e, mul_one]
  suffices z : g * ε * g' - ε = 0 by rw [← congrArg (· * g) (sub_eq_zero.1 z), mul_assoc, e', mul_one]
  generalize g * ε * g' = η at h1 id' d3
  have cm : ε * η = η * ε := ext_of_mulVec_single fun i => inj _ _ (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, (hε _).1, h1, h1, (hε _).1, mul_assoc])
  have expIdentity : (η - ε) * (η - ε) * (η - ε) = η - ε := by
    have u : η * ε * η = η * ε := by rw [mul_assoc, cm, ← mul_assoc, id']
    have v : η * ε * ε = η * ε := by rw [mul_assoc, id]
    simp only [mul_sub, sub_mul, id, id', cm, u, v]
    abel
  generalize η - ε = d at d3 expIdentity
  generalize (Matrix.of a * ε - ε * Matrix.of a) * g' = A at d3
  have natDegreeBound : ∀ k : ℕ, ∃ B, d = (3 : ℤ) ^ k • B := fun k => by
    induction k with
    | zero => exact ⟨d, by rw [pow_zero, one_smul]⟩
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih
      exact ⟨B * A * d, by rw [← smul_mul_assoc, pow_succ, ← smul_mul_smul_comm, ← hB, ← d3, expIdentity]⟩
  ext i j
  obtain ⟨B, hB⟩ := natDegreeBound (d i j).natAbs
  refine Int.eq_zero_of_abs_lt_dvd ⟨B i j, congrFun (congrFun hB i) j⟩ ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.lt_pow_self (by norm_num)
theorem subMembershipIff_2 (lv : F.CanonicalHeightsImpl) {M : ℕ} (h3 : 3 ∣ M) (γ : memPts (D.n + D'.n)) :
    γ ∈ (sumInProof D D').subMembership M ↔ ∃ α ∈ D.subMembership M, ∃ β ∈ D'.subMembership M, γ = evalEqZero α β := by
  have k : ∀ α β, evalEqZero α β ∈ (sumInProof D D').subMembership M ↔ α ∈ D.subMembership M ∧ β ∈ D'.subMembership M := fun α β =>
    (((lv (sumInProof D D') M).1 _).trans ((and_congr (iffElimBoundMapMul α β) (expSymIff_5 M α β)).trans and_and_and_comm)).trans
      (and_congr ((lv D M).1 α) ((lv D' M).1 β)).symm
  refine ⟨fun h => ?_, by rintro ⟨α, a, β, b, rfl⟩; exact (k α β).2 ⟨a, b⟩⟩
  have b : ∀ γ : memPts (D.n + D'.n), γ ∈ (sumInProof D D').subMembership M → ∃ p, γ.1 = bkImpl ℤ p := fun γ h => by
    obtain ⟨a, c⟩ := ((lv (sumInProof D D') M).1 γ).1 h
    refine gIdentity_21 (mulIdentity_748 (L := lieInProof_7 D.L D'.L) (sumInProof D D').mem (by rw [← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]) (fun u => ?_)
      a.1 γ.mul_inv fun i j => (Int.natCast_dvd_natCast.2 h3).trans (c i j))
    obtain ⟨v, w, rfl⟩ := uEqElimBound u
    simp only [elimBoundIdentity_3, elimBoundIdentity_6, ← map_mul, Prod.mk_mul_mk, one_mulVec, zero_mulVec, valueEqZero, mul_one, one_mul, mul_zero, zero_mul,
      and_self]
  obtain ⟨p, hp⟩ := b γ h
  obtain ⟨q, hq⟩ := b γ⁻¹ (((sumInProof D D').subMembership M).inv_mem h)
  have e1 : p * q = 1 := injectiveInProof_143 (by rw [map_mul, map_one, ← hp, ← hq, γ.mul_inv])
  have e2 : q * p = 1 := injectiveInProof_143 (by rw [map_mul, map_one, ← hp, ← hq, γ.inv_mul])
  obtain rfl : γ = evalEqZero ⟨p.1, q.1, congrArg Prod.fst e1, congrArg Prod.fst e2⟩ ⟨p.2, q.2, congrArg Prod.snd e1, congrArg Prod.snd e2⟩ :=
    Units.ext hp
  exact ⟨_, ((k _ _).1 h).1, _, ((k _ _).1 h).2, rfl⟩

end PureShimura.RelAevalAllRelData
