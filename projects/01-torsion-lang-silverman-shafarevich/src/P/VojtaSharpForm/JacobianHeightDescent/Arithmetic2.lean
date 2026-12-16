module
public import P.VojtaSharpForm.JacobianHeightDescent.GermCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Arithmetic.V.UltrafilterLogDerivatives
open Fintype (card)

section MatrixSpanCondition
variable {K F : Type} [Field K] [Field F] (z : PointImpl K F)

private theorem evalIdentity_13 (y : z.A) : z.val y = z.φ y := by simp [PointImpl.val, y.2]

private theorem addNePadicValRat {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  have h := evalIdentity_13 z (⟨a, ha⟩ + ⟨b, hb⟩)
  rw [map_add] at h
  exact h.trans (congrArg₂ _ (evalIdentity_13 z ⟨a, ha⟩).symm (evalIdentity_13 z ⟨b, hb⟩).symm)

private theorem algebraMapInProof_2 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  have h := evalIdentity_13 z (⟨a, ha⟩ * ⟨b, hb⟩)
  rw [map_mul] at h
  exact h.trans (congrArg₂ _ (evalIdentity_13 z ⟨a, ha⟩).symm (evalIdentity_13 z ⟨b, hb⟩).symm)

private theorem padicValIntIdentity (n : ℤ) : z.val (n : K) = n := by
  have h := evalIdentity_13 z (n : z.A)
  rw [map_intCast] at h
  simpa using h

private theorem valueEqZero_2 : z.val (0 : K) = 0 := by
  simpa using padicValIntIdentity z 0

private theorem algebraMapEqSum {α : Type} (s : Finset α) (a : α → K) (h : ∀ x, a x ∈ z.A) :
    z.val (∑ x ∈ s, a x) = ∑ x ∈ s, z.val (a x) := by
  classical
  refine Finset.induction_on s (by simpa using valueEqZero_2 z) ?_
  intro x s hx ih
  rw [Finset.sum_insert hx, Finset.sum_insert hx, addNePadicValRat z (h x) (sum_mem fun y _ => h y), ih]

end MatrixSpanCondition

private theorem oMembership_7 (𝒢 : Germ ℚ) (r : ℚ) : (r : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (r : 𝒢.K) = r := by
  have hden : ((r.den : ℤ) : 𝒢.K) ∈ 𝒢.z.A := intCast_mem _ _
  have hValuationPolynomial : 𝒢.z.val ((r.den : ℤ) : 𝒢.K) = r.den := by simpa using padicValIntIdentity 𝒢.z r.den
  have hd0Impl : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hinv := 𝒢.isLocal _ hden (by rw [hValuationPolynomial]; exact hd0Impl)
  have hnum : ((r.num : ℤ) : 𝒢.K) ∈ 𝒢.z.A := intCast_mem _ _
  have hr : (r : 𝒢.K) = (r.num : 𝒢.K) * ((r.den : ℤ) : 𝒢.K)⁻¹ := by
    rw [Rat.cast_def]; push_cast; ring
  have hv1 : 𝒢.z.val ((r.den : ℤ) : 𝒢.K) * 𝒢.z.val (((r.den : ℤ) : 𝒢.K)⁻¹) = 1 := by
    rw [← algebraMapInProof_2 𝒢.z hden hinv, mul_inv_cancel₀ (by exact_mod_cast r.den_nz)]
    simpa using padicValIntIdentity 𝒢.z (K := 𝒢.K) 1
  rw [hValuationPolynomial] at hv1
  refine ⟨hr ▸ mul_mem hnum hinv, ?_⟩
  rw [hr, algebraMapInProof_2 𝒢.z hnum hinv, padicValIntIdentity, eq_inv_of_mul_eq_one_right hv1]
  rw [← div_eq_mul_inv]
  exact Rat.num_div_den r

section IndexMatrixCondition
variable {K κ ν : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (Ψ : ν → K)

private def submoduleInProof_591 (n : ℕ) : Submodule ℚ (ν → K) :=
  Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length ≤ n ∧ x = foldrInProof_4 v ℓ ∘ Ψ}

private theorem foldrIdentity_6 (i : κ) (ℓ : List κ) (g : K) :
    foldrInProof_4 v (i :: ℓ) g = v i (foldrInProof_4 v ℓ g) := rfl

private theorem sumIdentity_9 [Fintype κ] (c : κ → ℚ) (y : K) :
    (∑ a, (c a : K) • v a) y = ∑ a, (c a : K) * v a y := by
  simp [Derivation.smul_apply]

private theorem submoduleMembership_187 [Fintype κ] {n : ℕ} (d : Derivation ℚ K K) (c : κ → ℚ)
    (hd : ∀ y, d y = ∑ a, (c a : K) * v a y) {g : ν → K} (hg : g ∈ submoduleInProof_591 v Ψ n) :
    ⇑d ∘ g ∈ submoduleInProof_591 v Ψ (n + 1) := by
  have key : submoduleInProof_591 v Ψ n ≤ (submoduleInProof_591 v Ψ (n + 1)).comap (d.toLinearMap.compLeft ν) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ℓ, hℓ, rfl⟩
    have h : d.toLinearMap.compLeft ν (foldrInProof_4 v ℓ ∘ Ψ) =
        ∑ a, c a • (foldrInProof_4 v (a :: ℓ) ∘ Ψ) := by
      funext l
      change d (foldrInProof_4 v ℓ (Ψ l)) = _
      rw [hd]
      simp [Finset.sum_apply, Rat.smul_def, foldrIdentity_6]
    simp only [SetLike.mem_coe, Submodule.mem_comap, h]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a :: ℓ, by simp; omega, rfl⟩)
  exact key hg

private theorem gMembership_42 {n N : ℕ} (h : n < N) {g : ν → K} (hg : g ∈ submoduleInProof_591 v Ψ n) :
    g ∈ normStrictBound v Ψ N := by
  have key : submoduleInProof_591 v Ψ n ≤ (normStrictBound v Ψ N).restrictScalars ℚ := Submodule.span_le.mpr (by
    rintro _ ⟨ℓ, hℓ, rfl⟩
    exact Submodule.subset_span ⟨ℓ, by omega, rfl⟩)
  exact key hg

private theorem foldrMemSubmodule [Fintype κ] (E : Matrix κ κ ℚ) (ℓ : List κ) :
    foldrInProof_4 (fun i => ∑ b, (E i b : K) • v b) ℓ ∘ Ψ ∈ submoduleInProof_591 v Ψ ℓ.length := by
  induction ℓ with
  | nil => exact Submodule.subset_span ⟨[], le_rfl, rfl⟩
  | cons i ℓ ih => exact submoduleMembership_187 v Ψ _ (E i) (sumIdentity_9 v (E i)) ih

end IndexMatrixCondition

section RestrictIsOpenBaseSecData
variable (𝒢 : Germ ℚ) {κ ν : Type} [Fintype ν] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)

omit [Fintype ν] in
private theorem submoduleMembership_159 {j n : ℕ}
    (hA : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, foldrInProof_4 v ℓ (Ψ l) ∈ 𝒢.z.A) (hn : n ≤ j)
    {g : ν → 𝒢.K} (hg : g ∈ submoduleInProof_591 v Ψ n) :
    (∀ l, g l ∈ 𝒢.z.A) ∧ ∀ N, n < N → 𝒢.z.val ∘ g ∈ 𝒢.submoduleInProof_206 v Ψ N := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ℓ, hℓ, rfl⟩ := hx
    exact ⟨fun l => hA ℓ (hℓ.trans hn) l, fun N hN => Submodule.subset_span ⟨ℓ, by omega, rfl⟩⟩
  | zero =>
    refine ⟨fun _ => zero_mem _, fun N _ => ?_⟩
    have h0 : 𝒢.z.val ∘ (0 : ν → 𝒢.K) = 0 := funext fun _ => valueEqZero_2 𝒢.z
    rw [h0]
    exact zero_mem _
  | add x y _ _ hx hy =>
    refine ⟨fun l => add_mem (hx.1 l) (hy.1 l), fun N hN => ?_⟩
    have h : 𝒢.z.val ∘ (x + y) = 𝒢.z.val ∘ x + 𝒢.z.val ∘ y :=
      funext fun l => addNePadicValRat 𝒢.z (hx.1 l) (hy.1 l)
    rw [h]
    exact add_mem (hx.2 N hN) (hy.2 N hN)
  | smul r x _ hx =>
    have hr := oMembership_7 𝒢 r
    have hm : ∀ l, (r • x) l = (r : 𝒢.K) * x l := fun l => by simp [Rat.smul_def]
    refine ⟨fun l => by rw [hm]; exact mul_mem hr.1 (hx.1 l), fun N hN => ?_⟩
    have h : 𝒢.z.val ∘ (r • x) = r • (𝒢.z.val ∘ x) := funext fun l => by
      rw [Function.comp_apply, hm, algebraMapInProof_2 𝒢.z hr.1 (hx.1 l), hr.2]
      simp
    rw [h]
    exact Submodule.smul_mem _ r (hx.2 N hN)

private theorem matrixGtSubmodule {N m : ℕ} (b : Matrix (Fin m) ν 𝒢.K) (Q : Matrix ν (Fin m) ℤ)
    (d : Derivation ℚ 𝒢.K 𝒢.K)
    (hQ : ∀ x ∈ normStrictBound v Ψ N, x = (x ᵥ* Q.map ((↑) : ℤ → 𝒢.K)) ᵥ* b)
    (hb : ∀ i, 𝒢.z.val ∘ b i ∈ 𝒢.submoduleInProof_206 v Ψ N)
    (hMem_21 : ∀ i l, b i l ∈ 𝒢.z.A) (padicNormInProof_5 : ∀ i l, d (b i l) ∈ 𝒢.z.A)
    {g : ν → 𝒢.K} (hg : g ∈ normStrictBound v Ψ N) (hgA : ∀ l, g l ∈ 𝒢.z.A) (padicNormInProof_4 : ∀ l, d (g l) ∈ 𝒢.z.A) :
    𝒢.z.val ∘ (⇑d ∘ g) - (𝒢.z.val ∘ g) ᵥ*
      (Q.map ((↑) : ℤ → ℚ) * Matrix.of fun i l => 𝒢.z.val (d (b i l))) ∈ 𝒢.submoduleInProof_206 v Ψ N := by
  obtain ⟨y, hy⟩ : ∃ y : Fin m → 𝒢.K, y = fun i => ∑ l, g l * (Q l i : 𝒢.K) := ⟨_, rfl⟩
  have hOneLeMul_3 : ∀ l i, ((Q l i : ℤ) : 𝒢.K) ∈ 𝒢.z.A := fun _ _ => intCast_mem _ _
  have hyA : ∀ i, y i ∈ 𝒢.z.A := fun i => by
    rw [hy]
    exact sum_mem fun l _ => mul_mem (hgA l) (hOneLeMul_3 l i)
  have hdy : ∀ i, d (y i) = ∑ l, (Q l i : 𝒢.K) * d (g l) := fun i => by
    rw [hy, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, Derivation.map_intCast, smul_zero, zero_add, smul_eq_mul]
  have hPadicNorm_5 : ∀ i, d (y i) ∈ 𝒢.z.A := fun i => by
    rw [hdy]
    exact sum_mem fun l _ => mul_mem (hOneLeMul_3 l i) (padicNormInProof_4 l)
  have hvy : ∀ i, 𝒢.z.val (y i) = ((𝒢.z.val ∘ g) ᵥ* Q.map ((↑) : ℤ → ℚ)) i := fun i => by
    rw [hy, algebraMapEqSum 𝒢.z _ _ fun l => mul_mem (hgA l) (hOneLeMul_3 l i)]
    simp only [vecMul, dotProduct, Function.comp_apply, Matrix.map_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [algebraMapInProof_2 𝒢.z (hgA l) (hOneLeMul_3 l i), padicValIntIdentity]
  have hgl : ∀ l, g l = ∑ i, y i * b i l := fun l => by
    have h := congrFun (hQ g hg) l
    rw [hy]
    simpa [vecMul, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h
  have htermImpl : ∀ i l, y i * b i l ∈ 𝒢.z.A := fun i l => mul_mem (hyA i) (hMem_21 i l)
  have hAddIdentity_294 : ∀ i l, y i * d (b i l) + b i l * d (y i) ∈ 𝒢.z.A := fun i l =>
    add_mem (mul_mem (hyA i) (padicNormInProof_5 i l)) (mul_mem (hMem_21 i l) (hPadicNorm_5 i))
  have hPadicNorm_4 : ∀ l, 𝒢.z.val (d (g l)) =
      ∑ i, (𝒢.z.val (y i) * 𝒢.z.val (d (b i l)) + 𝒢.z.val (b i l) * 𝒢.z.val (d (y i))) :=
        fun l => by
    have h : d (g l) = ∑ i, (y i * d (b i l) + b i l * d (y i)) := by
      conv_lhs => rw [hgl l]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h, algebraMapEqSum 𝒢.z _ _ fun i => hAddIdentity_294 i l]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [addNePadicValRat 𝒢.z (mul_mem (hyA i) (padicNormInProof_5 i l)) (mul_mem (hMem_21 i l) (hPadicNorm_5 i)),
      algebraMapInProof_2 𝒢.z (hyA i) (padicNormInProof_5 i l), algebraMapInProof_2 𝒢.z (hMem_21 i l) (hPadicNorm_5 i)]
  have heq : 𝒢.z.val ∘ (⇑d ∘ g) - (𝒢.z.val ∘ g) ᵥ*
      (Q.map ((↑) : ℤ → ℚ) * Matrix.of fun i l => 𝒢.z.val (d (b i l))) =
      ∑ i, 𝒢.z.val (d (y i)) • (𝒢.z.val ∘ b i) := by
    have hv' : (𝒢.z.val ∘ g) ᵥ* Q.map ((↑) : ℤ → ℚ) = fun i => 𝒢.z.val (y i) :=
      funext fun i => (hvy i).symm
    funext l
    rw [← vecMul_vecMul, hv']
    simp only [Pi.sub_apply, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hPadicNorm_4 l]
    simp only [vecMul, dotProduct, Matrix.of_apply]
    rw [Finset.sum_add_distrib, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i)

end RestrictIsOpenBaseSecData

private theorem padicNormLeOne_6 {q : ℕ} [Fact q.Prime] {α : Type} (s : Finset α) (F : α → ℚ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ a ∈ s, (padicNorm q (F a) : ℝ) ≤ B) :
    (padicNorm q (∑ a ∈ s, F a) : ℝ) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc (padicNorm q (F a + ∑ x ∈ s, F x) : ℝ)
        ≤ max (padicNorm q (F a) : ℝ) (padicNorm q (∑ x ∈ s, F x) : ℝ) := by
          exact_mod_cast padicNorm.nonarchimedean
      _ ≤ B := max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem foldrLeElim (padicNormInProof : PrimesMatrixCondition_2) (𝒢 : Germ ℚ) (j : ℕ) {ι κ ν : Type}
    [Finite ι] [Fintype κ] [Fintype ν] (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)
    (E : Matrix κ κ ℚ) (w : Option Nat.Primes) (ε M : ℝ)
    (hf : ∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A)
    (hΨ : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, foldrInProof_4 v ℓ (Ψ l) ∈ 𝒢.z.A)
    (hch : ∀ i ≤ j, 𝒢.MatrixCardCondition_3 f v Ψ i) (hε : 0 ≤ ε)
    (hE : ∀ i, CoeffCondition_6 w ε (𝒢.z.val ∘ f) ((E * 𝒢.mvPolynomialIffEval v f) i))
    (hM : ∀ l, elimPadicNorm w (𝒢.z.val (Ψ l)) ≤ M) (ℓ : List κ) (hℓ : ℓ.length ≤ j) :
    ∃ x : ν → ℚ,
      x - 𝒢.z.val ∘ foldrInProof_4 (fun i => ∑ b, (E i b : 𝒢.K) • v b) ℓ ∘ Ψ ∈ 𝒢.submoduleInProof_206 v Ψ ℓ.length ∧
        ∀ l, elimPadicNorm w (x l) ≤ M * (w.elim (card ν * ε) fun _ => 1) ^ ℓ.length := by
  classical
  have := Fintype.ofFinite ι
  set e : κ → Derivation ℚ 𝒢.K 𝒢.K := fun i => ∑ b, (E i b : 𝒢.K) • v b with he
  induction ℓ with
  | nil =>
    refine ⟨𝒢.z.val ∘ Ψ, ?_, fun l => by simpa using hM l⟩
    have h0 : 𝒢.z.val ∘ Ψ - 𝒢.z.val ∘ foldrInProof_4 e [] ∘ Ψ = 0 := sub_self _
    rw [h0]
    exact zero_mem _
  | cons i hMap_8 ih =>
    have hn : hMap_8.length + 1 ≤ j := by simpa using hℓ
    obtain ⟨x', hHsucc, hSpanEqSpanMono⟩ := ih (by omega)
    obtain ⟨m, b, Q, hm, hQ, hb, hbf, hQ1Impl⟩ := hch (hMap_8.length + 1) hn w
    choose k c realInProof_40 using hbf
    have hd : ∀ y, e i y = ∑ a, (E i a : 𝒢.K) * v a y := sumIdentity_9 v (E i)
    have hbeqImpl : ∀ i' l, b i' l = f (k i' l) - c i' l := fun i' l => by
      rw [← (realInProof_40 i' l).1]; ring
    have hMem_21 : ∀ i' l, b i' l ∈ 𝒢.z.A := fun i' l => by
      rw [hbeqImpl]; exact sub_mem (hf _).1 (intCast_mem _ _)
    have hHbasis_3 : ∀ k', e i (f k') ∈ 𝒢.z.A := fun k' => by
      rw [hd]; exact sum_mem fun a _ => mul_mem (oMembership_7 𝒢 _).1 ((hf k').2.2 a)
    have hdb : ∀ i' l, e i (b i' l) = e i (f (k i' l)) := fun i' l => by
      rw [hbeqImpl, map_sub, Derivation.map_intCast, sub_zero]
    have padicNormInProof_5 : ∀ i' l, e i (b i' l) ∈ 𝒢.z.A := fun i' l => by rw [hdb]; exact hHbasis_3 _
    have hMulIdentity_480 : ∀ k', 𝒢.z.val (e i (f k')) = (E * 𝒢.mvPolynomialIffEval v f) i k' := fun k' => by
      rw [hd, algebraMapEqSum 𝒢.z _ _ fun a => mul_mem (oMembership_7 𝒢 _).1 ((hf k').2.2 a),
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [algebraMapInProof_2 𝒢.z (oMembership_7 𝒢 _).1 ((hf k').2.2 a), (oMembership_7 𝒢 _).2]
      rfl
    have aevalInProof_82 : ∀ i' l, 𝒢.z.val (e i (b i' l)) = (E * 𝒢.mvPolynomialIffEval v f) i (k i' l) := fun i' l => by
      rw [hdb, hMulIdentity_480]
    set P : Matrix ν ν ℚ := Q.map ((↑) : ℤ → ℚ) * Matrix.of fun i' l => 𝒢.z.val (e i (b i' l))
      with hP
    have key : ∀ n, n ≤ hMap_8.length → ∀ g ∈ submoduleInProof_591 v Ψ n,
        𝒢.z.val ∘ (⇑(e i) ∘ g) - (𝒢.z.val ∘ g) ᵥ* P ∈ 𝒢.submoduleInProof_206 v Ψ (hMap_8.length + 1) ∧
          𝒢.z.val ∘ (⇑(e i) ∘ g) ∈ 𝒢.submoduleInProof_206 v Ψ (n + 2) := by
      intro n hnl g hg
      have torsionPoints := submoduleMembership_187 v Ψ (e i) (E i) hd hg
      have hgvImpl := submoduleMembership_159 𝒢 v Ψ hΨ (by omega) hg
      have hSubmoduleMembershipIdentity_2 := submoduleMembership_159 𝒢 v Ψ hΨ (by omega) torsionPoints
      exact ⟨matrixGtSubmodule 𝒢 v Ψ (N := hMap_8.length + 1) b Q (e i) hQ hb hMem_21 padicNormInProof_5
        (gMembership_42 v Ψ (by omega) hg) hgvImpl.1 hSubmoduleMembershipIdentity_2.1, hSubmoduleMembershipIdentity_2.2 (n + 2) (by omega)⟩
    have hmapImpl : 𝒢.submoduleInProof_206 v Ψ hMap_8.length ≤
        (𝒢.submoduleInProof_206 v Ψ (hMap_8.length + 1)).comap (Matrix.vecMulLinear P) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨padicNormInProof_8, padicNormInProof_7, rfl⟩
      have hk := key padicNormInProof_8.length (by omega) _ (Submodule.subset_span ⟨padicNormInProof_8, le_rfl, rfl⟩)
      simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.vecMulLinear_apply]
      rw [← sub_sub_cancel (𝒢.z.val ∘ (⇑(e i) ∘ (foldrInProof_4 v padicNormInProof_8 ∘ Ψ)))
        ((𝒢.z.val ∘ (foldrInProof_4 v padicNormInProof_8 ∘ Ψ)) ᵥ* P)]
      exact sub_mem (Submodule.span_mono (by
        rintro _ ⟨primesInProof_25, hPowIdentity_40, rfl⟩; exact ⟨primesInProof_25, by omega, rfl⟩) hk.2) hk.1
    have hY := foldrMemSubmodule v Ψ E hMap_8
    have hKeyIdentity := (key hMap_8.length le_rfl _ hY).1
    refine ⟨x' ᵥ* P, ?_, ?_⟩
    · have hsplit : x' ᵥ* P - 𝒢.z.val ∘ foldrInProof_4 e (i :: hMap_8) ∘ Ψ =
          (x' - 𝒢.z.val ∘ foldrInProof_4 e hMap_8 ∘ Ψ) ᵥ* P -
            (𝒢.z.val ∘ (⇑(e i) ∘ (foldrInProof_4 e hMap_8 ∘ Ψ)) - (𝒢.z.val ∘ foldrInProof_4 e hMap_8 ∘ Ψ) ᵥ* P) := by
        rw [Matrix.sub_vecMul]
        have : 𝒢.z.val ∘ foldrInProof_4 e (i :: hMap_8) ∘ Ψ = 𝒢.z.val ∘ (⇑(e i) ∘ (foldrInProof_4 e hMap_8 ∘ Ψ)) := rfl
        rw [this]
        abel
      rw [hsplit, List.length_cons]
      exact sub_mem (hmapImpl hHsucc) hKeyIdentity
    · intro l
      have hxl : (x' ᵥ* P) l =
          ∑ i', (∑ l', x' l' * (Q l' i' : ℚ)) * (E * 𝒢.mvPolynomialIffEval v f) i (k i' l) := by
        rw [hP, ← vecMul_vecMul]
        simp only [vecMul, dotProduct, Matrix.map_apply, Matrix.of_apply, aevalInProof_82]
      have hball := fun i' => ((padicNormInProof ι (𝒢.z.val ∘ f) (fun k' => (hf k').2.1)).2 w ε _).1 (hE i)
        (k i' l) |>.1 (realInProof_40 i' l).2
      rw [hxl, List.length_cons]
      rcases w with _ | q
      ·
        simp only [elimPadicNorm, Option.elim] at hSpanEqSpanMono hball ⊢
        set B := M * ((card ν : ℝ) * ε) ^ hMap_8.length with hB
        have hB0 : 0 ≤ B := (abs_nonneg _).trans (hSpanEqSpanMono l)
        have hcoord : ∀ i', |((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ)| ≤ B := fun i' => by
          have hQi : ∑ l', |((Q l' i' : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hQ1Impl rfl i'
          push_cast
          calc |∑ l', (x' l' : ℝ) * ((Q l' i' : ℤ) : ℝ)|
              ≤ ∑ l', |(x' l' : ℝ)| * |((Q l' i' : ℤ) : ℝ)| := by
                simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun l' => (x' l' : ℝ) *
                  ((Q l' i' : ℤ) : ℝ)) Finset.univ
            _ ≤ ∑ l', B * |((Q l' i' : ℤ) : ℝ)| :=
                Finset.sum_le_sum fun l' _ => mul_le_mul_of_nonneg_right (hSpanEqSpanMono l') (abs_nonneg _)
            _ = B * ∑ l', |((Q l' i' : ℤ) : ℝ)| := (Finset.mul_sum _ _ _).symm
            _ ≤ B * 1 := mul_le_mul_of_nonneg_left hQi hB0
            _ = B := mul_one B
        rw [Rat.cast_sum]
        simp only [Rat.cast_mul]
        calc |∑ i', ((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ) * ((E * 𝒢.mvPolynomialIffEval v f) i (k i' l) : ℝ)|
            ≤ ∑ i', |((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ)| *
                |((E * 𝒢.mvPolynomialIffEval v f) i (k i' l) : ℝ)| := by
              simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun i' =>
                ((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ) * ((E * 𝒢.mvPolynomialIffEval v f) i (k i' l) : ℝ))
                Finset.univ
          _ ≤ ∑ _i' : Fin m, B * ε :=
              Finset.sum_le_sum fun i' _ => mul_le_mul (hcoord i') (hball i') (abs_nonneg _) hB0
          _ = m * (B * ε) := by simp
          _ ≤ card ν * (B * ε) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (mul_nonneg hB0 hε)
          _ = M * ((card ν : ℝ) * ε) ^ (hMap_8.length + 1) := by rw [hB]; ring
      ·
        have : Fact (q : ℕ).Prime := ⟨q.2⟩
        simp only [elimPadicNorm, Option.elim, one_pow, mul_one] at hSpanEqSpanMono hball ⊢
        have hM0Impl : 0 ≤ M := le_trans (by exact_mod_cast padicNorm.nonneg _) (hSpanEqSpanMono l)
        refine padicNormLeOne_6 _ _ hM0Impl fun i' _ => ?_
        rw [padicNorm.mul, Rat.cast_mul]
        refine le_trans (mul_le_mul ?_ (hball i') (by exact_mod_cast padicNorm.nonneg _) hM0Impl)
          (mul_one M).le
        refine padicNormLeOne_6 _ _ hM0Impl fun l' _ => ?_
        rw [padicNorm.mul, Rat.cast_mul]
        calc ((padicNorm q (x' l') : ℚ) : ℝ) * ((padicNorm q (Q l' i' : ℚ) : ℚ) : ℝ) ≤ M * 1 :=
              mul_le_mul (hSpanEqSpanMono l') (by exact_mod_cast padicNorm.of_int _)
                (by exact_mod_cast padicNorm.nonneg _) hM0Impl
          _ = M := mul_one M

public theorem arithmeticInProof_200 : SubmoduleConditionCondition_32 := by
  intro _ padicNormInProof 𝒢 j ι κ ν _ _ _ _ f v Ψ E w ε M hf hΨ hch hε hE hM ℓ hℓ
  exact foldrLeElim padicNormInProof 𝒢 j f v Ψ E w ε M hf hΨ hch hε hE hM ℓ hℓ

end Arithmetic.V.SharpForm
