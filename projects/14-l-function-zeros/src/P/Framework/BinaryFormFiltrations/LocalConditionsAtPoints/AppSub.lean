module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.GradedFamily
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ComapEqTruncTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem iffKeyInf {J : Type} [Fintype J] {A : J → M.Sub ι} {x} : x ∈ (⨅ j, A j).1 ↔ ∀ j, x ∈ (A j).1 := by
  rw [← Finset.inf_univ_eq_iInf, infIff]; simp

theorem submoduleSystemEqSub {J : Type} (t : Matrix κ ι K) (A : J → M.Sub ι) :
    SubmoduleSystem.Sub.map t (⨆ j, A j : M.Sub ι) = (⨆ j, (A j).map t : M.Sub κ) := FiniteMassSubmoduleSystem.submoduleSystemEqSub t A

theorem aEqB_9 {A B : M.Sub ι} (h : A ≤ B) (h' : rank B ≤ rank A) : A = B := aEqB_4 h h'

theorem addBound_21 (s t : Matrix κ ι K) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact addIff_3.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (arithmeticActionIdentity_5 s t x).symm⟩

theorem sumLeB_2 {J : Type} (s : Finset J) (t : J → Matrix κ ι K) {A : M.Sub ι} {B : M.Sub κ}
    (h : ∀ j ∈ s, A.map (t j) ≤ B) : A.map (∑ j ∈ s, t j) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (addBound_21 _ _ A).trans (sup_le (h j (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem subInfBotEq {t : Matrix κ ι K} (ht : comap t (⊥ : M.Sub κ) = ⊥) (A : M.Sub ι) :
    rank (M := M) (A.map t) = rank A := by
  rw [eq_comm, rank_eq_rank_map_add_rank_inf_ker t A, ht, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem comapSubmoduleEqBot_2 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) : comap t (⊥ : M.Sub ι) = ⊥ :=
  comapSubmoduleEqBot (Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht))

theorem comapSubmoduleEqA [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.map t).comap t = A := by
  rw [algebraMapEqI, comapSubmoduleEqBot_2 ht, sup_bot_eq]

theorem comapSubmoduleIdentity_24 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    A.comap t = A.map t⁻¹ :=
  (comapSubmoduleIdentity (Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht))
    (Matrix.mul_nonsing_inv t (isUnit_iff_ne_zero.2 ht)) A).symm

theorem comapSubmoduleEqA_2 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.comap t).map t = A := by
  rw [comapSubmoduleEqSub, subEqTop_5 (Matrix.mul_nonsing_inv t (isUnit_iff_ne_zero.2 ht)), top_inf_eq]

theorem comapSubmoduleInfCommEq {μ : Type} [Fintype μ] {J : Matrix μ κ K} {t : Matrix κ ι K}
    (ht : comap t (⊥ : M.Sub κ) = ⊥) (hJImpl : comap J (⊥ : M.Sub μ) = (⊤ : M.Sub ι).map t) (B : M.Sub κ) :
    rank B = rank (M := M) (B.map J) + rank (M := M) (B.comap t) := by
  rw [rank_eq_rank_map_add_rank_inf_ker J B, hJImpl, inf_comm, ← comapSubmoduleEqSub, subInfBotEq ht]

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] (f : ∀ j, τ j → ι)

def subInProof_55 (A : ∀ j, M.Sub (τ j)) : M.Sub ι := ⨅ j, (A j).comap (selImpl K (f j))

theorem iffApp {A : ∀ j, M.Sub (τ j)} {x} : x ∈ (subInProof_55 f A).1 ↔ ∀ j, x ∘ f j ∈ (A j).1 :=
  iffKeyInf.trans (forall_congr' fun _ => comapSubmoduleIff_2)

theorem iffIffForallAndGt (A B : ∀ j, M.Sub (τ j)) :
    subInProof_55 f A ⊓ subInProof_55 f B = subInProof_55 f fun j => A j ⊓ B j :=
  aEqB fun x => by simp only [iffIff, iffApp, forall_and]

theorem iffAppLe {t : Matrix ι κ K} {B : M.Sub κ} {A : ∀ j, M.Sub (τ j)}
    (h : ∀ j, B.map (t.submatrix (f j) id) ≤ A j) : B.map t ≤ subInProof_55 f A := by
  rintro _ ⟨x, hx, rfl⟩
  refine (iffApp _).2 fun j => ?_
  convert h j ⟨x, hx, rfl⟩ using 1
  funext k; simp [arithmeticActionEqSum]

variable {f} (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2)
include hf

omit [Fintype κ] in
theorem arithmeticActionIdentity_62 (t : Matrix κ ι K) (x : ι → M.W) :
    arithmeticAction M.W t x = ∑ j, arithmeticAction M.W (t.submatrix id (f j)) (x ∘ f j) := by
  funext k; simp only [arithmeticActionEqSum, Finset.sum_apply, Matrix.submatrix_apply, id, Function.comp_apply]
  rw [← (Equiv.ofBijective _ hf).sum_comp, Fintype.sum_sigma]
  rfl

theorem bBound_6 {t : Matrix κ ι K} {A : ∀ j, M.Sub (τ j)} {B : M.Sub κ}
    (h : ∀ j, (A j).map (t.submatrix id (f j)) ≤ B) : (subInProof_55 f A).map t ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticActionIdentity_62 hf]
  exact B.1.sum_mem fun j _ => h j ⟨x ∘ f j, (iffApp _).1 hx j, rfl⟩

open Classical in
private theorem insertEqBot (A : ∀ j, M.Sub (τ j)) (s : Finset J) {j : J} (hj : j ∉ s) :
    rank (subInProof_55 f fun i => if i ∈ insert j s then A i else ⊥) =
      rank (A j) + rank (subInProof_55 f fun i => if i ∈ s then A i else ⊥) := by
  have inj : ∀ {a b : J} {k : τ a} {l : τ b}, f a k = f b l → a = b ∧ HEq k l := fun e =>
    Sigma.mk.inj_iff.1 (hf.1 e)
  have statement_eq_proof_type : ∀ i, i ≠ j → (if i ∈ insert j s then A i else ⊥) = (if i ∈ s then A i else ⊥) :=
    fun i hij => by simp [Finset.mem_insert, hij]
  have himImpl : (subInProof_55 f fun i => if i ∈ insert j s then A i else ⊥).map (selImpl K (f j)) = A j := by
    refine le_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [arithmeticActionIdentity_7]; simpa using (iffApp _).1 hx j
    let x : ι → M.W := fun i => if h : ∃ k, f j k = i then y h.choose else 0
    have xj : x ∘ f j = y := funext fun k => by
      have h : ∃ k', f j k' = f j k := ⟨k, rfl⟩
      simpa [x, h] using congrArg y (eq_of_heq (inj h.choose_spec).2)
    have x0 : ∀ i, i ≠ j → x ∘ f i = 0 := fun i hij => funext fun k => by
      simp only [x, Function.comp_apply, Pi.zero_apply, dite_eq_right_iff]
      exact fun ⟨_, e⟩ => absurd (inj e).1.symm hij
    refine selIff.2 ⟨x, (iffApp _).2 fun i => ?_, xj⟩
    rcases eq_or_ne i j with rfl | hij
    · simpa [xj] using hy
    · simp [x0 i hij]
  have hkerImpl : (subInProof_55 f fun i => if i ∈ insert j s then A i else ⊥) ⊓ comap (selImpl K (f j)) ⊥ =
      subInProof_55 f fun i => if i ∈ s then A i else ⊥ := by
    refine aEqB fun x => ?_
    simp only [iffIff, iffApp, comapSubmoduleIff_2, subIff_3]
    refine ⟨fun ⟨h, h0⟩ i => ?_, fun h => ⟨fun i => ?_, by simpa [hj] using h j⟩⟩ <;>
      rcases eq_or_ne i j with rfl | hij
    · simp [hj, h0]
    · exact statement_eq_proof_type i hij ▸ h i
    · simp [show x ∘ f i = 0 by simpa [hj] using h i]
    · exact (statement_eq_proof_type i hij).symm ▸ h i
  rw [rank_eq_rank_map_add_rank_inf_ker (selImpl K (f j)), himImpl, hkerImpl]

theorem sumIdentity_34 (A : ∀ j, M.Sub (τ j)) : rank (subInProof_55 f A) = ∑ j, rank (A j) := by
  classical
  have key : ∀ s : Finset J, rank (subInProof_55 f fun i => if i ∈ s then A i else ⊥) = ∑ j ∈ s, rank (A j) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      have h0 : (subInProof_55 f fun i => if i ∈ (∅ : Finset J) then A i else ⊥) = ⊥ :=
        bot_unique fun x hx => subIff_3.2 <| funext fun i => by
          obtain ⟨⟨a, k⟩, rfl⟩ := hf.2 i
          simpa using congrFun ((iffApp _).1 hx a) k
      rw [h0, FiniteMassSubmoduleSystem.rank_bot, Finset.sum_empty]
    | insert j s hj ih => rw [insertEqBot hf A s hj, ih, Finset.sum_insert hj]
  simpa using key Finset.univ
end Blocks

section Hom
variable {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
  (hφ : ∀ A : M.Sub Unit, rank (M := N) (φ.app Unit A) = rank A)
include hφ

theorem appISupCongr (A : M.Sub ι) : rank (M := N) (φ.app ι A) = rank A := by
  classical
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Finset ι → M.Sub ι,
      ∀ s, Z s = (Finset.univ \ s).inf fun k => comap (selImpl K fun _ : Unit => k) ⊥ := ⟨_, fun _ => rfl⟩
  have key : ∀ s, rank (M := N) (φ.app ι (A ⊓ Z s)) = rank (A ⊓ Z s) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      have h0 : Z ∅ = ⊥ := by
        rw [hZImpl, Finset.sdiff_empty]
        exact bot_unique fun x hx => subIff_3.2 <| funext fun k =>
          congrFun (subIff_3.1 (comapSubmoduleIff_2.1 (infIff.1 hx k (Finset.mem_univ k)))) ()
      rw [h0, inf_bot_eq, φ.appEqBot, FiniteMassSubmoduleSystem.rank_bot, FiniteMassSubmoduleSystem.rank_bot]
    | insert i s hi ih =>
      have hs : Finset.univ \ s = insert i (Finset.univ \ insert i s) := by
        ext k; by_cases hk : k = i <;> simp [hk, hi]
      have hY : A ⊓ Z (insert i s) ⊓ comap (selImpl K fun _ : Unit => i) ⊥ = A ⊓ Z s := by
        rw [hZImpl s, hs, Finset.inf_insert, ← hZImpl, inf_comm (comap _ _) (Z _), inf_assoc]
      calc rank (M := N) (φ.app ι (A ⊓ Z (insert i s)))
          = rank (M := N) (φ.app Unit ((A ⊓ Z (insert i s)).map (selImpl K fun _ : Unit => i))) +
              rank (M := N) (φ.app ι (A ⊓ Z (insert i s) ⊓ comap (selImpl K fun _ : Unit => i) ⊥)) := by
            rw [φ.app_map, φ.appIdentity (A ⊓ Z (insert i s)), φ.app_comap, φ.appEqBot]; exact rank_eq_rank_map_add_rank_inf_ker _ _
        _ = rank (A ⊓ Z (insert i s)) := by rw [hφ, hY, ih, ← hY, ← rank_eq_rank_map_add_rank_inf_ker]
  simpa [hZImpl] using key Finset.univ

theorem appIdentity_7 {J : Type} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j : M.Sub ι) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  FiniteMassSubmoduleSystem.SubAppCondition.appIdentity_7 (fun _ _ B => appISupCongr φ hφ B) A
end Hom

end ComapEqTruncTheory
end BinaryForms
end ArithmeticProofFramework
