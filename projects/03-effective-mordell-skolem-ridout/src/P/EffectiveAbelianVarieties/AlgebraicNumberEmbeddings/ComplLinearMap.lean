import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.XMemQ
import P.EffectiveAbelianVarieties.AnalyticCones.LinearMapBilinForm
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AddMonoidHomMk2

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module
noncomputable section
namespace ThetaConstants.repEqZero

variable {K M : snocLast} {A B C : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g : ℕ} {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A}
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev subringAlgebraicNumbers (n : Type) : Type := Σ _ : Fin 8, n

def AddSubgroupCondition (L : AddSubgroup (ZmultiplesCarrier n)) (a : ZmultiplesCarrier n) : Prop := ∀ b ∈ L, ∃ z : ℤ, subIsSymm a b = z

structure AevalMatrixCondition (L : AddSubgroup (ZmultiplesCarrier n)) (T : ZmultiplesCarrier (subringAlgebraicNumbers n) ≃ₗ[ℚ] ZmultiplesCarrier (subringAlgebraicNumbers n)) (l : ℕ) : Prop where
  sp : ∀ a b, subIsSymm (T a) (T b) = subIsSymm a b
  ne : l ≠ 0
  low : ∀ a, (∀ i, continuousLinearMapProj i (T a) ∈ L) → a ∈ submoduleInProof_19 _
  up : ∀ a ∈ submoduleInProof_19 _, ∀ i, l • continuousLinearMapProj i (T a) ∈ L
  keep : ∀ y : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n, (∀ a ∈ L, y a ∈ L) → (∀ a, AddSubgroupCondition L a → AddSubgroupCondition L (y a)) →
    ∀ a ∈ submoduleInProof_19 _, T.symm (toFunMapAdd_2 (fun _ : Fin 8 => y) (T a)) ∈ submoduleInProof_19 _

def addSubgroupInProof_57 : AddSubgroup ℚ where
  carrier := {x | ∃ z : ℤ, x = z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by rw [p, q, Int.cast_add]⟩
  neg_mem' := fun ⟨a, p⟩ => ⟨-a, by rw [p, Int.cast_neg]⟩

def addSubgroupInProof_26 (L : AddSubgroup (ZmultiplesCarrier n)) : AddSubgroup (ZmultiplesCarrier n) where
  carrier := {a | ∀ b ∈ L, linearMapInProof_2 n a b ∈ addSubgroupInProof_57}
  zero_mem' := fun _ _ => by rw [map_zero]; exact zero_mem _
  add_mem' := fun p q b m => by rw [map_add]; exact add_mem (p b m) (q b m)
  neg_mem' := fun p b m => by rw [map_neg]; exact neg_mem (p b m)

def linearMapProj_2 (A : Matrix (Fin 4) (Fin 4) ℤ) : (Fin 4 → ZmultiplesCarrier n) →ₗ[ℚ] Fin 4 → ZmultiplesCarrier n :=
  LinearMap.pi fun i => ∑ j, A i j • LinearMap.proj j

def complLinearMap : (Fin 4 → ZmultiplesCarrier n) →ₗ[ℚ] (Fin 4 → ZmultiplesCarrier n) →ₗ[ℚ] ℚ :=
  ∑ i, (linearMapInProof_2 n).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

section
set_option linter.unusedSectionVars false
variable {G G' : AddSubgroup (ZmultiplesCarrier n)} {u v : Fin 4 → ZmultiplesCarrier n}

theorem sumIdentity_108 (A : Matrix (Fin 4) (Fin 4) ℤ) (u : Fin 4 → ZmultiplesCarrier n) (i) :
    linearMapProj_2 A u i = ∑ j, A i j • u j := by
  simp [linearMapProj_2]

theorem linearMapIdentity_5 (u v : Fin 4 → ZmultiplesCarrier n) : complLinearMap u v = ∑ i, linearMapInProof_2 n (u i) (v i) := by
  simp [complLinearMap]

theorem sumNegDistribSumCongrEq (u v : Fin 4 → ZmultiplesCarrier n) : complLinearMap u v = -complLinearMap v u := by
  rw [linearMapIdentity_5, linearMapIdentity_5, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => dotProductCommEq_6 _ _

theorem mapSumMapZsmulEq (A : Matrix (Fin 4) (Fin 4) ℤ) (u v : Fin 4 → ZmultiplesCarrier n) :
    complLinearMap u (linearMapProj_2 A v) = complLinearMap (linearMapProj_2 Aᵀ u) v := by
  simp only [linearMapIdentity_5, sumIdentity_108, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    transpose_apply]
  exact Finset.sum_comm

theorem matrixMulApplyEq_3 {A A' : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (h : A * A' = s • 1)
    (u : Fin 4 → ZmultiplesCarrier n) : linearMapProj_2 A (linearMapProj_2 A' u) = s • u := by
  funext i
  have : ∀ k, ∑ j, A i j * A' j k = if i = k then s else 0 := fun k => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) k
  simp only [sumIdentity_108, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, this]
  simp

theorem gMembership_8 (A : Matrix (Fin 4) (Fin 4) ℤ) (h : ∀ i, u i ∈ G) (i) : linearMapProj_2 A u i ∈ G :=
  sumIdentity_108 A u i ▸ sum_mem fun j _ => zsmul_mem (h j) _

theorem addSubgroupMembership_37 (h : ∀ i, u i ∈ addSubgroupInProof_26 G) (h' : ∀ i, v i ∈ G) : complLinearMap u v ∈ addSubgroupInProof_57 :=
  linearMapIdentity_5 u v ▸ sum_mem fun i _ => h i _ (h' i)

theorem addSubgroupMembership_28 (h : ∀ i, u i ∈ G) (h' : ∀ i, v i ∈ addSubgroupInProof_26 G) : complLinearMap u v ∈ addSubgroupInProof_57 :=
  sumNegDistribSumCongrEq u v ▸ neg_mem (addSubgroupMembership_37 h' h)

theorem addSubgroupMembership_25 (h : ∀ v : Fin 4 → ZmultiplesCarrier n, (∀ i, v i ∈ G) → complLinearMap u v ∈ addSubgroupInProof_57) (i) : u i ∈ addSubgroupInProof_26 G :=
  fun b m => by
    have := h (Pi.single i b) fun j => by
      rw [Pi.single_apply]
      split_ifs
      exacts [m, zero_mem _]
    rwa [linearMapIdentity_5, Finset.sum_eq_single i (fun j _ c => by rw [Pi.single_eq_of_ne c, map_zero])
      (by simp), Pi.single_eq_same] at this

theorem submoduleMembership_35 {m : ℕ} (k : ∀ a ∈ submoduleInProof_19 n, m • a ∈ G) {a : ZmultiplesCarrier n} (h : a ∈ addSubgroupInProof_26 G) : m • a ∈ submoduleInProof_19 n :=
  aMemSubmodule_3 fun b q => by
    have := h _ (k b q)
    rw [map_nsmul] at this
    rw [linearMapIdentity, map_nsmul]
    exact this

theorem xMemG (h : G ≤ submoduleInProof_19 n) {m : ℕ} (m0 : m ≠ 0) (k : ∀ a ∈ submoduleInProof_19 n, m • a ∈ G) {x : ZmultiplesCarrier n}
    (q : x ∈ addSubgroupInProof_26 (addSubgroupInProof_26 G)) : x ∈ G := by
  have c : ∀ y : ZmultiplesCarrier n, m • (m : ℚ)⁻¹ • y = y := fun y => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)]
  have := xMemQ_2 m0 (Q := G.comap (nsmulAddMonoidHom m)) k (x := (m : ℚ)⁻¹ • x)
    (by rw [c]; exact aMemSubmodule_3 fun b p => q b fun a r => zIdentity_12 p (h r)) fun b _ r => by
      have := q ((m : ℚ)⁻¹ • b) fun a p => by
        have := r ((m : ℚ)⁻¹ • a) (by change m • _ ∈ G; rwa [c]) (by rw [c]; exact h p)
        rw [linearMapIdentity, map_smul] at this
        rw [map_smul]
        exact this
      rw [map_smul] at this
      rw [linearMapIdentity, map_smul]
      exact this
  exact c x ▸ this

theorem addMemAddSubgroup (h : G ≤ submoduleInProof_19 n) {m : ℕ} (m0 : m ≠ 0) (k : ∀ a ∈ submoduleInProof_19 n, m • a ∈ G)
    {A : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (a₁ : A * Aᵀ = s • 1) (a₂ : Aᵀ * A = s • 1)
    (e : s + 1 = m * m) (u v : Fin 4 → ZmultiplesCarrier n) :
    ((∀ i, u i ∈ addSubgroupInProof_26 G) ∧ ∀ i, (v - linearMapProj_2 A u) i ∈ G) ↔ ∀ u' v' : Fin 4 → ZmultiplesCarrier n,
      (∀ i, u' i ∈ addSubgroupInProof_26 G) → (∀ i, (v' - linearMapProj_2 A u') i ∈ G) → complLinearMap u u' + complLinearMap v v' ∈ addSubgroupInProof_57 := by
  have le : G ≤ addSubgroupInProof_26 G := fun a p b q => zIdentity_12 (h p) (h q)
  have iso : ∀ u v : Fin 4 → ZmultiplesCarrier n, (∀ i, u i ∈ addSubgroupInProof_26 G) → (∀ i, (v - linearMapProj_2 A u) i ∈ G) →
      ∀ u' v' : Fin 4 → ZmultiplesCarrier n, (∀ i, u' i ∈ addSubgroupInProof_26 G) → (∀ i, (v' - linearMapProj_2 A u') i ∈ G) →
        complLinearMap u u' + complLinearMap v v' ∈ addSubgroupInProof_57 := fun u v p q u' v' p' q' => by
    obtain ⟨w, rfl⟩ : ∃ w, v = linearMapProj_2 A u + w := ⟨v - linearMapProj_2 A u, by abel⟩
    obtain ⟨w', rfl⟩ : ∃ w', v' = linearMapProj_2 A u' + w' := ⟨v' - linearMapProj_2 A u', by abel⟩
    rw [add_sub_cancel_left] at q q'
    have b₁ : complLinearMap (m • u) (m • u') ∈ addSubgroupInProof_57 :=
      linearMapIdentity_5 (m • u) (m • u') ▸ sum_mem fun i _ => zIdentity_12 (submoduleMembership_35 k (p i)) (submoduleMembership_35 k (p' i))
    have b₂ := addSubgroupMembership_37 (gMembership_8 A p) q'
    have b₃ := addSubgroupMembership_28 q (gMembership_8 A p')
    have b₄ := addSubgroupMembership_37 (fun i => le (q i)) q'
    have hLe_60 : complLinearMap (linearMapProj_2 A u) (linearMapProj_2 A u') = s * complLinearMap u u' := by
      rw [mapSumMapZsmulEq, matrixMulApplyEq_3 a₂, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
    have e' : (s : ℚ) + 1 = m * m := by exact_mod_cast e
    convert add_mem (add_mem b₁ b₂) (add_mem b₃ b₄) using 1
    simp only [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hLe_60]
    simp only [nsmul_eq_mul]
    linear_combination complLinearMap u u' * e'
  refine ⟨fun p u' v' => iso u v p.1 p.2 u' v', fun p => ?_⟩
  have pu := addSubgroupMembership_25 (u := u) (G := G) fun x q => by
    simpa using p x 0 (fun i => le (q i)) fun i => by
      rw [zero_sub]
      exact neg_mem (gMembership_8 A q i)
  have idealSpan := addSubgroupMembership_25 (u := v) (G := G) fun x q => by
    simpa using p 0 x (fun i => zero_mem _) (by simpa using q)
  refine ⟨pu, fun i => ?_⟩
  have finrankEqSubmodule : ∀ i, (v - linearMapProj_2 A u) i ∈ addSubgroupInProof_26 G := fun i => sub_mem (idealSpan i) (gMembership_8 A pu i)
  have pt := addSubgroupMembership_25 (u := linearMapProj_2 Aᵀ (v - linearMapProj_2 A u)) (G := addSubgroupInProof_26 G) fun x q => by
    have z : ∀ y : Fin 4 → ZmultiplesCarrier n, ∀ i, (linearMapProj_2 A y - linearMapProj_2 A y) i ∈ G := fun y i => by
      rw [sub_self]
      exact zero_mem _
    have := sub_mem (p x _ q (z x)) (iso u _ pu (z u) x _ q (z x))
    rwa [add_sub_add_left_eq_sub, ← LinearMap.sub_apply, ← map_sub, mapSumMapZsmulEq] at this
  have := gMembership_8 A (fun i => xMemG h m0 k (pt i)) i
  rw [matrixMulApplyEq_3 a₁] at this
  have := sub_mem (k _ (submoduleMembership_35 k (finrankEqSubmodule i))) this
  rwa [Pi.smul_apply, ← mul_smul, ← natCast_zsmul, ← sub_smul, Nat.cast_mul, ← e, add_sub_cancel_left,
    one_smul] at this

theorem mulEqAdd_17 {m : ℕ} (m0 : m ≠ 0) : ∃ (A : Matrix (Fin 4) (Fin 4) ℤ) (s : ℤ),
    A * Aᵀ = s • 1 ∧ Aᵀ * A = s • 1 ∧ s + 1 = m * m := by
  obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares (m * m - 1)
  have := Nat.mul_pos (Nat.pos_of_ne_zero m0) (Nat.pos_of_ne_zero m0)
  refine ⟨!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a],
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, ?_, ?_, by exact_mod_cast (by omega)⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end

end ThetaConstants.repEqZero

end
