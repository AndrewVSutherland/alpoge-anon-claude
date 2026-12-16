import Mathlib.NumberTheory.SumFourSquares
import P.ExplicitAbelianVarieties.TorsionGaloisAction.ExpDifferentiableCondition

section
open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K M : intermediateFieldAlgebraicClosure_2} {A B C : IrredInlCondition K} {e : algebraicClosureInProof →+* ℂ} {ε : ℚ →
    algebraicClosureInProof} {g : ℕ} {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A}
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev ExplicitBoundsAbelianVarietyCarrier (n : Type) : Type := Σ _ : Fin 8, n

def ExplicitBoundsCondition_41 (L : AddSubgroup (ExplicitBoundsCarrier n)) (a : ExplicitBoundsCarrier n) : Prop :=
  ∀ b ∈ L, ∃ z : ℤ, explicitBounds_7 a b = z

structure AddSubgroupLowSubmoduleMapNsmulData (L : AddSubgroup (ExplicitBoundsCarrier n))
    (T : ExplicitBoundsCarrier (ExplicitBoundsAbelianVarietyCarrier n) ≃ₗ[ℚ] ExplicitBoundsCarrier (ExplicitBoundsAbelianVarietyCarrier n)) (l : ℕ) : Prop where
  sp : ∀ a b, explicitBounds_7 (T a) (T b) = explicitBounds_7 a b
  ne : l ≠ 0
  low : ∀ a, (∀ i, linearMapFunLeft i (T a) ∈ L) → a ∈ submoduleInProof_55 _
  up : ∀ a ∈ submoduleInProof_55 _, ∀ i, l • linearMapFunLeft i (T a) ∈ L
  keep : ∀ y : ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier n, (∀ a ∈ L, y a ∈ L) →
    (∀ a, ExplicitBoundsCondition_41 L a → ExplicitBoundsCondition_41 L (y a)) →
    ∀ a ∈ submoduleInProof_55 _, T.symm (linearMapProdMap (fun _ : Fin 8 => y) (T a)) ∈ submoduleInProof_55 _

def addSubgroupInProof_78 : AddSubgroup ℚ where
  carrier := {x | ∃ z : ℤ, x = z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by rw [p, q, Int.cast_add]⟩
  neg_mem' := fun ⟨a, p⟩ => ⟨-a, by rw [p, Int.cast_neg]⟩

def addSubgroupInProof_15 (L : AddSubgroup (ExplicitBoundsCarrier n)) : AddSubgroup (ExplicitBoundsCarrier n) where
  carrier := {a | ∀ b ∈ L, linearMapInProof_3 n a b ∈ addSubgroupInProof_78}
  zero_mem' := fun _ _ => by rw [map_zero]; exact zero_mem _
  add_mem' := fun p q b m => by rw [map_add]; exact add_mem (p b m) (q b m)
  neg_mem' := fun p b m => by rw [map_neg]; exact neg_mem (p b m)

def linearMapProj_3 (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (Fin 4 → ExplicitBoundsCarrier n) →ₗ[ℚ] Fin 4 → ExplicitBoundsCarrier n :=
  LinearMap.pi fun i => ∑ j, A i j • LinearMap.proj j

def linearMapCompl : (Fin 4 → ExplicitBoundsCarrier n) →ₗ[ℚ] (Fin 4 → ExplicitBoundsCarrier n) →ₗ[ℚ] ℚ :=
  ∑ i, (linearMapInProof_3 n).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

section
variable {G G' : AddSubgroup (ExplicitBoundsCarrier n)} {u v : Fin 4 → ExplicitBoundsCarrier n}

theorem sumIdentity_207 (A : Matrix (Fin 4) (Fin 4) ℤ) (u : Fin 4 → ExplicitBoundsCarrier n) (i) :
    linearMapProj_3 A u i = ∑ j, A i j • u j := by
  simp [linearMapProj_3]

theorem linearMapIdentity_15 (u v : Fin 4 → ExplicitBoundsCarrier n) :
    linearMapCompl u v = ∑ i, linearMapInProof_3 n (u i) (v i) := by
  simp [linearMapCompl]

theorem sumNegDistribSumCongrEq_2 (u v : Fin 4 → ExplicitBoundsCarrier n) :
    linearMapCompl u v = -linearMapCompl v u := by
  rw [linearMapIdentity_15, linearMapIdentity_15, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => dotProductCommEq_7 _ _

theorem mapSumMapZsmulEq_2 (A : Matrix (Fin 4) (Fin 4) ℤ) (u v : Fin 4 →
    ExplicitBoundsCarrier n) :
    linearMapCompl u (linearMapProj_3 A v) = linearMapCompl (linearMapProj_3 Aᵀ u) v := by
  simp only [linearMapIdentity_15, sumIdentity_207, map_sum, map_zsmul, LinearMap.sum_apply,
    LinearMap.smul_apply,
    transpose_apply]
  exact Finset.sum_comm

theorem matrixMulApplyEq_4 {A A' : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ}
    (h : A * A' = s • 1)
    (u : Fin 4 → ExplicitBoundsCarrier n) : linearMapProj_3 A (linearMapProj_3 A' u) = s • u := by
  funext i
  have : ∀ k, ∑ j, A i j * A' j k = if i = k then s else 0 := fun k => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) k
  simp only [sumIdentity_207, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, this]
  simp

theorem gMembership_16 (A : Matrix (Fin 4) (Fin 4) ℤ) (h : ∀ i, u i ∈ G) (i) :
    linearMapProj_3 A u i ∈ G :=
  sumIdentity_207 A u i ▸ sum_mem fun j _ => zsmul_mem (h j) _

theorem addSubgroupMembership_36 (h : ∀ i, u i ∈ addSubgroupInProof_15 G) (h' : ∀ i, v i ∈ G) :
    linearMapCompl u v ∈ addSubgroupInProof_78 :=
  linearMapIdentity_15 u v ▸ sum_mem fun i _ => h i _ (h' i)

theorem addSubgroupMembership_42 (h : ∀ i, u i ∈ G) (h' : ∀ i, v i ∈ addSubgroupInProof_15 G) :
    linearMapCompl u v ∈ addSubgroupInProof_78 :=
  sumNegDistribSumCongrEq_2 u v ▸ neg_mem (addSubgroupMembership_36 h' h)

theorem addSubgroupMembership_24 (h : ∀ v : Fin 4 → ExplicitBoundsCarrier n, (∀ i, v i ∈ G) →
    linearMapCompl u v ∈ addSubgroupInProof_78) (i) : u i ∈ addSubgroupInProof_15 G :=
  fun b m => by
    have := h (Pi.single i b) fun j => by
      rw [Pi.single_apply]
      split_ifs
      exacts [m, zero_mem _]
    rwa [linearMapIdentity_15, Finset.sum_eq_single i (fun j _ c => by
      rw [Pi.single_eq_of_ne c, map_zero])
      (by simp), Pi.single_eq_same] at this

theorem submoduleMembership_73 {m : ℕ} (k : ∀ a ∈ submoduleInProof_55 n,
    m • a ∈ G) {a : ExplicitBoundsCarrier n} (h : a ∈ addSubgroupInProof_15 G) : m • a ∈ submoduleInProof_55 n :=
  aMemSubmodule_7 fun b q => by
    have := h _ (k b q)
    rw [map_nsmul] at this
    rw [linearMapIdentity_9, map_nsmul]
    exact this

theorem xMemG_2 (h : G ≤ submoduleInProof_55 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ submoduleInProof_55 n, m • a ∈ G) {x : ExplicitBoundsCarrier n}
    (q : x ∈ addSubgroupInProof_15 (addSubgroupInProof_15 G)) : x ∈ G := by
  have c : ∀ y : ExplicitBoundsCarrier n, m • (m : ℚ)⁻¹ • y = y := fun y => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)]
  have := xMemQ m0 (Q := G.comap (nsmulAddMonoidHom m)) k
    (x := (m : ℚ)⁻¹ • x)
    (by
      rw [c]
      exact aMemSubmodule_7 fun b p => q b fun a r =>
        zIdentity_21 p (h r)) fun b _ r => by
      have := q ((m : ℚ)⁻¹ • b) fun a p => by
        have := r ((m : ℚ)⁻¹ • a) (by change m • _ ∈ G; rwa [c]) (by rw [c]; exact h p)
        rw [linearMapIdentity_9, map_smul] at this
        rw [map_smul]
        exact this
      rw [map_smul] at this
      rw [linearMapIdentity_9, map_smul]
      exact this
  exact c x ▸ this

theorem addMemAddSubgroup_2 (h : G ≤ submoduleInProof_55 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ submoduleInProof_55 n, m • a ∈ G)
    {A : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (a₁ : A * Aᵀ = s • 1) (a₂ : Aᵀ * A = s • 1)
    (e : s + 1 = m * m) (u v : Fin 4 → ExplicitBoundsCarrier n) :
    ((∀ i, u i ∈ addSubgroupInProof_15 G) ∧ ∀ i, (v - linearMapProj_3 A u) i ∈ G) ↔ ∀ u' v' : Fin 4 →
      ExplicitBoundsCarrier n,
      (∀ i, u' i ∈ addSubgroupInProof_15 G) → (∀ i, (v' - linearMapProj_3 A u') i ∈ G) →
        linearMapCompl u u' + linearMapCompl v v' ∈ addSubgroupInProof_78 := by
  have le : G ≤ addSubgroupInProof_15 G :=
    fun a p b q => zIdentity_21 (h p) (h q)
  have iso : ∀ u v : Fin 4 → ExplicitBoundsCarrier n, (∀ i, u i ∈ addSubgroupInProof_15 G) →
    (∀ i, (v - linearMapProj_3 A u) i ∈ G) →
      ∀ u' v' : Fin 4 → ExplicitBoundsCarrier n, (∀ i, u' i ∈ addSubgroupInProof_15 G) →
        (∀ i, (v' - linearMapProj_3 A u') i ∈ G) →
        linearMapCompl u u' + linearMapCompl v v' ∈ addSubgroupInProof_78 := fun u v p q u' v' p' q' => by
    obtain ⟨w, rfl⟩ : ∃ w, v = linearMapProj_3 A u + w := ⟨v - linearMapProj_3 A u, by abel⟩
    obtain ⟨w', rfl⟩ : ∃ w', v' = linearMapProj_3 A u' + w' := ⟨v' - linearMapProj_3 A u', by abel⟩
    rw [add_sub_cancel_left] at q q'
    have b₁ : linearMapCompl (m • u) (m • u') ∈ addSubgroupInProof_78 :=
      linearMapIdentity_15 (m • u) (m • u') ▸ sum_mem fun i _ =>
        zIdentity_21 (submoduleMembership_73 k
          (p i)) (submoduleMembership_73 k (p' i))
    have b₂ := addSubgroupMembership_36 (gMembership_16 A p) q'
    have b₃ := addSubgroupMembership_42 q (gMembership_16 A p')
    have b₄ := addSubgroupMembership_36 (fun i => le (q i)) q'
    have hLe_60 : linearMapCompl (linearMapProj_3 A u) (linearMapProj_3 A u') = s * linearMapCompl u
      u' := by
      rw [mapSumMapZsmulEq_2, matrixMulApplyEq_4 a₂, map_zsmul,
        LinearMap.smul_apply, zsmul_eq_mul]
    have e' : (s : ℚ) + 1 = m * m := by exact_mod_cast e
    convert add_mem (add_mem b₁ b₂) (add_mem b₃ b₄) using 1
    simp only [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hLe_60]
    simp only [nsmul_eq_mul]
    linear_combination linearMapCompl u u' * e'
  refine ⟨fun p u' v' => iso u v p.1 p.2 u' v', fun p => ?_⟩
  have pu := addSubgroupMembership_24 (u := u) (G := G) fun x q => by
    simpa using p x 0 (fun i => le (q i)) fun i => by
      rw [zero_sub]
      exact neg_mem (gMembership_16 A q i)
  have idealSpan := addSubgroupMembership_24 (u := v) (G := G) fun x q => by
    simpa using p 0 x (fun i => zero_mem _) (by simpa using q)
  refine ⟨pu, fun i => ?_⟩
  have finrankEqSubmodule : ∀ i, (v - linearMapProj_3 A u) i ∈ addSubgroupInProof_15 G :=
    fun i => sub_mem (idealSpan i) (gMembership_16 A pu i)
  have pt := addSubgroupMembership_24 (u := linearMapProj_3 Aᵀ (v - linearMapProj_3 A u))
    (G := addSubgroupInProof_15 G) fun x q => by
    have z : ∀ y : Fin 4 → ExplicitBoundsCarrier n, ∀ i, (linearMapProj_3 A y - linearMapProj_3 A y) i ∈ G :=
      fun y i => by
      rw [sub_self]
      exact zero_mem _
    have := sub_mem (p x _ q (z x)) (iso u _ pu (z u) x _ q (z x))
    rwa [add_sub_add_left_eq_sub, ← LinearMap.sub_apply, ← map_sub,
      mapSumMapZsmulEq_2] at this
  have := gMembership_16 A (fun i => xMemG_2 h m0 k (pt i)) i
  rw [matrixMulApplyEq_4 a₁] at this
  have := sub_mem (k _ (submoduleMembership_73 k (finrankEqSubmodule i))) this
  rwa [Pi.smul_apply, ← mul_smul, ← natCast_zsmul, ← sub_smul, Nat.cast_mul, ← e,
    add_sub_cancel_left,
    one_smul] at this

theorem mulEqAdd_35 {m : ℕ} (m0 : m ≠ 0) :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℤ) (s : ℤ),
    A * Aᵀ = s • 1 ∧ Aᵀ * A = s • 1 ∧ s + 1 = m * m := by
  obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares (m * m - 1)
  have := Nat.mul_pos (Nat.pos_of_ne_zero m0) (Nat.pos_of_ne_zero m0)
  refine ⟨!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a],
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, ?_, ?_, by exact_mod_cast (by omega)⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end

section
open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K M : intermediateFieldAlgebraicClosure_2} {A B C : IrredInlCondition K} {e : algebraicClosureInProof →+* ℂ} {ε : ℚ →
    algebraicClosureInProof} {g : ℕ} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)}
  {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A}
variable {T : ExplicitBoundsCarrier (ExplicitBoundsAbelianVarietyCarrier (Fin g)) ≃ₗ[ℚ] ExplicitBoundsCarrier (ExplicitBoundsAbelianVarietyCarrier (Fin g))} {l : ℕ}

theorem AddSubgroupLowSubmoduleMapNsmulData.submoduleIdentity_92 (h : KerSubmoduleIsOfFinAddOrderData A X π)
    (z : AddSubgroupLowSubmoduleMapNsmulData π.ker T l) {γ : algebraicClosureInProof_2 K} (f : ExplicitBoundsAbelianVariety A ε γ) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : ExplicitBoundsCarrier (Fin g) →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)), c ∣ N →
      (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
        ∀ b, π (N • b) = 0 → γ.1 (ε (explicitBounds_7 a b)) = ε (explicitBounds_7 (U a) (U b))) →
      ∀ a, 8 • a ∈ submoduleInProof_55 _ →
        T.symm (linearMapProdMap (fun _ : Fin 8 => U) (T a)) - a ∈ submoduleInProof_55 _ := by
  obtain ⟨k₁, m, m0, k₂⟩ := h.ker
  have t := X.avImpl.matrixInProof_21 2 le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = m * (m * 8) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by rw [hc]; positivity
  refine ⟨c, c0, fun N U ⟨d, hd⟩ u a ha => ?_⟩
  have lv : ∀ {j : ℕ} {a}, j ∣ c → π (j • a) = 0 → π (N • a) = 0 := fun ⟨i, p⟩ q => by
    rw [hd, p, mul_assoc, mul_comm, mul_smul, map_nsmul, q, smul_zero]
  have l1 : ∀ {a}, π a = 0 → π (N • a) = 0 := fun q => by rw [map_nsmul, q, smul_zero]
  have u1 : ∀ {a}, π a = 0 → π (U a) = 0 := fun q => by rw [← (u _ (l1 q)).1, q, smul_zero]
  have hIsUnitEqFrame : ∀ a, π (8 • a) = 0 → π (U a - a) = 0 := fun a q => by
    rw [map_sub, ← (u _ (lv ⟨m * m, by rw [hc]; ring⟩ q)).1, f.1 _ (map_nsmul π 8 a ▸ q), sub_self]
  obtain ⟨y, hy⟩ : ∃ y : ExplicitBoundsCarrier (Fin g) →ₗ[ℚ] ExplicitBoundsCarrier (Fin g), ∀ a, y (8 • a) = U a - a :=
    ⟨(8 : ℚ)⁻¹ • (U - LinearMap.id), fun a => by
      rw [map_nsmul, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num⟩
  convert z.keep y (fun x q => ?_) (fun x q b hb => ?_) _ ha using 1
  · refine T.injective (aEqB_68 fun i => ?_)
    rw [map_sub, T.apply_symm_apply, T.apply_symm_apply, map_sub, explicitBoundsEq_2,
      explicitBoundsEq_2, map_nsmul T,
      map_nsmul (linearMapFunLeft i), hy]
  · obtain ⟨x, rfl⟩ := aIdentity_25 (m := 8) (by decide) x
    exact hy x ▸ hIsUnitEqFrame x q
  obtain ⟨x, rfl⟩ := aIdentity_25 (m := 8) (by decide) x
  have x1 : π (c • x) = 0 := by
    rw [hc, mul_smul, mul_smul]
    exact k₂ _ (aMemSubmodule_7 fun w p => by
      simpa only [linearMapIdentity_9, map_nsmul, LinearMap.smul_apply,
        smul_comm m 8] using q _ (k₂ w p))
  obtain ⟨b, rfl⟩ := aIdentity_25 c0 b
  have b1Impl : c • γ⁻¹ • π b = 0 := by rw [← smul_comm, ← map_nsmul, hb, smul_zero]
  obtain ⟨s, hs⟩ := h.gEqInl _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨c, Nat.pos_of_ne_zero c0, b1Impl⟩)
  rw [← hs, ← map_nsmul] at b1Impl
  have w1Impl : π (b - U s) = 0 := by
    rw [map_sub, ← (u _ (lv dvd_rfl b1Impl)).1, hs, smul_inv_smul, sub_self]
  obtain ⟨v, hvImpl⟩ := aIdentity_25 (m := 8) (by decide) (c • s)
  obtain ⟨z₁, e₁⟩ := zIdentity_17 (k₁ (u1 x1)) (k₁ w1Impl)
  obtain ⟨z₂, e₂⟩ := zIdentity_17 (k₁ x1) (k₁ w1Impl)
  obtain ⟨z₃, e₃⟩ := q _ (hIsUnitEqFrame v (hvImpl ▸ b1Impl))
  obtain ⟨hLtTwoPowSelf, e₄⟩ := q _ b1Impl
  have e₅ := (u x (lv dvd_rfl x1)).2 _ (l1 b1Impl)
  have e₆ : explicitBounds_7 x (c • s) = hLtTwoPowSelf * (1 / 8) := by
    rw [← e₄, linearMapIdentity_9 (8 • x), map_nsmul (linearMapInProof_3 _), LinearMap.smul_apply,
      nsmul_eq_mul, linearMapIdentity_9]
    ring
  rw [e₆, (mulEqPow_18 t _ _).1, map_zpow₀, f.2, ← (mulEqPow_18 t _ _).1,
    ← e₆] at e₅
  have e₇ : ε (explicitBounds_7 (U x) (U (c • s)) - explicitBounds_7 x (c • s)) = 1 :=
    mul_right_cancel₀ (mulEqPow_18 t 0 _).2
    (by rw [← t.add, sub_add_cancel, one_mul, e₅])
  obtain ⟨hPowIdentity_23, e₈⟩ := (mulIff_29 _).1 ((X.minpolyIdentity.ex _).symm.trans (by
    rw [two_mul, t.add, e₇, one_mul, map_one]))
  have hSubIdentity_6 := congrArg (fun w => explicitBounds_7 x (U w - w)) hvImpl
  refine ⟨z₁ - z₂ - z₃ + hPowIdentity_23, ?_⟩
  simp only [hy]
  simp only [linearMapIdentity_9, map_sub, map_nsmul, LinearMap.sub_apply,
    LinearMap.smul_apply] at e₁ e₂ e₃ e₈ hSubIdentity_6 ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ e₃ e₈ hSubIdentity_6 ⊢
  push_cast at *
  linear_combination e₁ - e₂ - e₃ + e₈ - hSubIdentity_6

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end
