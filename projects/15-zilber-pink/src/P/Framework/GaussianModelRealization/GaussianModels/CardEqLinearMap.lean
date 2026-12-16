module

public import P.Framework.GaussianModelRealization.GaussianModels.Left
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Reindex

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagReadTheory
open SubmoduleSystem.Sub

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype κ] in
private theorem monomialMemK {M : SubmoduleSystem.{0} ℚ} {X : M.Sub Unit} {x : μ → M.W} (hx : x ∈ (pow μ X).1)
    (p : Matrix κ μ ℚ) (k : κ) : (fun _ => arithmeticAction _ p x k) ∈ X.1 :=
  iffIffConst.1 ((arithmeticActionSumMemLe (Matrix.of fun (_ : Unit) m => p k m) X).trans (nIdentity X).le)
    (specIffTop.2 ⟨x, hx, funext fun _ => by simp [arithmeticActionEqSum]⟩)

private theorem subIffLeSupRightLe {M : SubmoduleSystem.{0} ℚ} (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit)
    (X : M.Sub Unit) : pow μ X ≤ mvPolynomialIffEval p fun k => K k ⊔ X :=
  iffIffConst.2 fun _ hx => subIff_7.2 fun k => iffIffConst.1 le_sup_right (monomialMemK hx p k)

section logPos
variable {M : CompleteMeasuredSubmoduleSystem.{0} ℚ} {A B : M.toSubmoduleSystem.Sub Unit} (W : SubReadSurjReadData M A B) (hBA : B ≤ A)
include hBA

theorem readEqRel_3 {S : M.toSubmoduleSystem.Sub μ} (hB : pow μ B ≤ S) (hA : S ≤ pow μ A) :
    FiniteMassSubmoduleSystem.rank (W.read μ S) = (M.rel S (pow μ B)).toReal := by
  rw [FiniteMassSubmoduleSystem.rank, ← W.hReadEqBot μ, W.relIdentity_15 μ _ _ hB hA le_rfl (SubmoduleSystem.Sub.spanBound_2 hBA)]

theorem readIdentity_3 (q : Matrix μ ι ℚ) {U : ι → M.toSubmoduleSystem.Sub Unit} (hU : ∀ i, U i ≤ A) :
    W.read μ (detNeZero_2 q U ⊔ pow μ B) = detNeZero_2 q fun i => W.read Unit (U i ⊔ B) := by
  classical
  have hV i : U i ⊔ B ≤ A := sup_le (hU i) hBA
  have hc (i : ι) : columnImage (fun m => q m i) (U i ⊔ B) ⊔ pow μ B ≤ pow μ A :=
    sup_le ((scalarColumnImageBound _ _).trans (SubmoduleSystem.Sub.spanBound_2 (hV i))) (SubmoduleSystem.Sub.spanBound_2 hBA)
  have key (s : Finset ι) :
      W.read μ ((s.sup fun i => columnImage (fun m => q m i) (U i ⊔ B)) ⊔ pow μ B) =
      s.sup fun i => columnImage (fun m => q m i) (W.read Unit (U i ⊔ B)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty, bot_sup_eq]; exact W.hReadEqBot μ
    | insert j s _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert, sup_sup_distrib_right, W.hTBound μ _ _ le_sup_right
        (hc j) le_sup_right (sup_le (Finset.sup_le fun i _ => le_sup_left.trans (hc i))
        (SubmoduleSystem.Sub.spanBound_2 hBA)), ih]
      exact congrArg (· ⊔ _) (W.matrixSub_6 _ (U j ⊔ B) ((nIdentity B).trans_le le_sup_right)
        ((hV j).trans_eq (nIdentity A).symm))
  refine Eq.trans (congrArg _ (le_antisymm (sup_le_sup_right (bBound_7 fun i => ?_) _)
    (sup_le (bBound_7 fun i => ?_) le_sup_right))) (key univ)
  · exact (scalarColumnImageInclusion _ le_sup_left).trans (scalarColumnImageBound_4 q (fun i => U i ⊔ B) i)
  · rw [scalarColumnImageIdentity]
    exact sup_le ((scalarColumnImageBound_4 q U i).trans le_sup_left) ((scalarColumnImageBound _ _).trans le_sup_right)

theorem readIdentity_4 (p : Matrix κ μ ℚ) {K : κ → M.toSubmoduleSystem.Sub Unit} (hB : ∀ k, B ≤ K k)
    (hA : ∀ k, K k ≤ A) : W.read μ (pow μ A ⊓ mvPolynomialIffEval p K) = mvPolynomialIffEval p fun k => W.read Unit (K k) := by
  classical
  have hMatrixBound_13 := SubmoduleSystem.Sub.spanBound_2 (ι := μ) hBA
  have hr k : pow μ B ≤ (K k).comap fun _ m => p k m :=
    comapSubmoduleIff_3.1 ((arithmeticActionSumMemLe _ B).trans ((nIdentity B).trans_le (hB k)))
  suffices ∀ s : Finset κ, W.read μ (pow μ A ⊓ s.inf fun k => (K k).comap fun _ m => p k m) =
      s.inf fun k => (W.read Unit (K k)).comap fun _ m => p k m from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, inf_top_eq]; exact W.hReadEqTop μ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_inf_distrib_left, W.readIdentity μ _ _
      (le_inf hMatrixBound_13 (hr j)) inf_le_left (le_inf hMatrixBound_13 (Finset.le_inf fun k _ => hr k)) inf_le_left,
      ih, W.matrixSub_8 (fun _ m => p j m) (K j) ((nIdentity B).trans_le (hB j))
        ((hA j).trans_eq (nIdentity A).symm)]
end logPos

def subMembership {C ι : Type} (h : ℝ) (a : ι → C) : ι → Tag C := fun i => ⟨a i, h⟩

section readInProof
variable {C R : Type} {r : CardMonoCondition C R} (ρ : PreorderSubMonotoneTagData r) {c₀ : C} {r₀ : R}

theorem leRfl_13 (u : C) : r.TagMatrixCondition u u := fun _ _ _ _ => le_rfl
theorem leRfl_15 (τ : R) : r.TagMatrixCondition_2 τ τ := fun _ _ _ _ => le_rfl

theorem relIdentity_27 [DecidableEq μ] (a : ι → Tag C) (k₀ : Tag R) (q : Matrix μ ι ℚ) :
    ρ.M.rel (detNeZero_2 q (ρ.U ∘ a)) (pow μ (ρ.K k₀)) = r.N (fun _ => k₀) a q := by
  have h := ρ.rel_eq a (fun _ : μ => k₀) 1 q
  rw [Matrix.one_mul] at h
  rw [← matrixIdentity_109]
  exact h

theorem leSupMemUnivLe_4 (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)

theorem lowBound (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) :=
  Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem lowBoundSupLeSupLeftLe {u : C} (h : r.TagMatrixCondition u c₀) (c : ℝ) (k₀ : Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.lowBound_2 h c fun _ : Unit => k₀).trans (sup_le_sup_left (lowBound ρ _ ()) _)

theorem arithmeticActionMembership_6 (a : ι → Tag C) (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ) (k : κ) {x}
    (hx : x ∈ (detNeZero_2 q (ρ.U ∘ a)).1) : (fun _ => arithmeticAction _ p x k) ∈ (ρ.high a).1 :=
  monomialMemK (iffIffConst.1 (bBoundSpanBoundLe q (leSupMemUnivLe_4 ρ a)) hx) p k

variable {a : ι → C} {b : κ → R} (ha : ∀ i, r.TagMatrixCondition (a i) c₀) (hb : ∀ k, r.TagMatrixCondition_2 (b k) r₀)
  (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ)

include hb in
theorem subMembershipBound_8 :
    detNeZero_2 q (ρ.U ∘ subMembership 0 a) ⊓ pow μ (ρ.K ⟨r₀, 0⟩) ≤ mvPolynomialIffEval p (ρ.K ∘ subMembership 0 b) :=
  iffIffConst.2 fun _ hx => subIff_7.2 fun k => iffIffConst.1 (ρ.tagIsGLBLe (hb k) 0 (subMembership 0 a))
    ⟨monomialMemK hx.2 p k, arithmeticActionMembership_6 ρ _ q p k hx.1⟩

include hb in
theorem subMembershipIdentity_26 [DecidableEq μ] :
    r.N (subMembership 0 b) (subMembership 0 a) (p * q) +
      ρ.M.rel (detNeZero_2 q (ρ.U ∘ subMembership 0 a) ⊓ mvPolynomialIffEval p (ρ.K ∘ subMembership 0 b)) (pow μ (ρ.K ⟨r₀, 0⟩)) =
      r.N (subMembership 0 fun _ => r₀) (subMembership 0 a) q := by
  have h := ρ.M.rel_add (le_inf inf_le_left (subMembershipBound_8 ρ (a := a) hb q p)) inf_le_left
  rw [ρ.M.rel_inf, ρ.M.rel_inf, relIdentity_27 ρ, ρ.rel_eq,
    ρ.M.relIdentity_3 (B' := pow μ (ρ.K ⟨r₀, 0⟩)) (inf_congr_left
    (inf_le_inf_right _ inf_le_left) (inf_le_right.trans inf_le_right))] at h
  exact h.symm

include ha hb in
theorem subMembershipIdentity_27 :
    (detNeZero_2 q (ρ.U ∘ subMembership 0 a) ⊔ pow μ (ρ.K ⟨r₀, 0⟩)) ⊓
        mvPolynomialIffEval p (fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) =
      detNeZero_2 q (ρ.U ∘ subMembership 0 a) ⊓ mvPolynomialIffEval p (ρ.K ∘ subMembership 0 b) ⊔ pow μ (ρ.K ⟨r₀, 0⟩) := by
  rw [sup_comm, sup_inf_assoc_of_le _ (subIffLeSupRightLe p _ _), sup_comm]
  congr 1
  refine le_antisymm (le_inf inf_le_left (iffIffConst.2 fun x hx => subIff_7.2 fun k => ?_))
    (le_inf inf_le_left (iffIffConst.2 fun x hx => subIff_7.2 fun k => ?_))
  · let a' : Option ι → Tag C := fun o => o.elim ⟨c₀, 0⟩ (subMembership 0 a)
    have hk := subIff_7.1 hx.2 k
    rw [subMatrixEq_2] at hk
    obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.1 hk
    have hz' : z ∈ (ρ.high a').1 := by
      rw [← add_sub_cancel_left u z, e]
      exact sub_mem (iffIffConst.1 (Finset.sup_le fun i _ => leSupMemUnivLe_4 ρ a' (some i) :
        ρ.high (subMembership 0 a) ≤ _) (arithmeticActionMembership_6 ρ _ q p k hx.1)) (iffIffConst.1 (leSupMemUnivLe_4 ρ a' none) hu.1)
    rw [← e]
    exact add_mem hu.2 (iffIffConst.1 (ρ.tagIsGLBLe (hb k) 0 a') ⟨hz, hz'⟩)
  · let b' : Bool → Tag R := fun t => cond t ⟨b k, 0⟩ ⟨r₀, 0⟩
    have hy := iffIffConst.1 (Finset.sup_le fun i _ => ρ.lowBound_2 (ha i) 0 b' :
      ρ.high (subMembership 0 a) ≤ _) (arithmeticActionMembership_6 ρ _ q p k hx.1)
    rw [subMatrixEq_2] at hy
    obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.1 hy
    rw [subMatrixEq_2, ← e]
    refine Submodule.add_mem_sup ⟨hu, ?_⟩ (iffIffConst.1 (lowBound ρ b' false) hz)
    rw [← add_sub_cancel_right u z, e]
    exact sub_mem (subIff_7.1 hx.2 k) (iffIffConst.1 (lowBound ρ b' true) hz)

abbrev AddMonoidAlgebraCondition (c₀ : C) (r₀ : R) := SubReadSurjReadData ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩)

variable {ρ} (W : AddMonoidAlgebraCondition ρ c₀ r₀)

def evalDistinct (u : C) : W.N.Sub Unit := W.read Unit (ρ.U ⟨u, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
def cardEqLinearMap (τ : R) : W.N.Sub Unit := W.read Unit (ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)

theorem evalDistinctEqTop : evalDistinct W c₀ = ⊤ := by rw [evalDistinct, ← W.hReadEqTop Unit, nIdentity]

theorem botIdentity_18 : cardEqLinearMap W r₀ = ⊥ := by
  rw [cardEqLinearMap, sup_eq_right.2 (inf_le_right (a := ρ.U ⟨c₀, 0⟩)), ← W.hReadEqBot Unit, nIdentity]

include ha hb in
theorem evalDistinctSubMembership_2 :
    FiniteMassSubmoduleSystem.rank (M := W.N) (detNeZero_2 q (fun i => evalDistinct W (a i)) ⊓ mvPolynomialIffEval p fun k => cardEqLinearMap W (b k)) =
      r.N (subMembership 0 fun _ => r₀) (subMembership 0 a) q - r.N (subMembership 0 b) (subMembership 0 a) (p * q) := by
  classical
  have hU i : (ρ.U ∘ subMembership 0 a) i ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := lowBoundSupLeSupLeftLe ρ (ha i) 0 _
  have hP := SubmoduleSystem.Sub.spanBound_2 (ι := μ) (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ ρ.U ⟨c₀, 0⟩ ⊔ _)
  have hC := sup_le (bBoundSpanBoundLe q hU) hP
  have e := subMembershipIdentity_26 ρ (a := a) hb q p
  have hNeInProof := ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans_eq e)
  rw [show (detNeZero_2 q fun i => evalDistinct W (a i)) = _ from (readIdentity_3 W le_sup_right q hU).symm,
    show (mvPolynomialIffEval p fun k => cardEqLinearMap W (b k)) = _ from (readIdentity_4 W le_sup_right p (K := fun k =>
      ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (fun _ => le_sup_right)
      fun _ => sup_le_sup_right inf_le_left _).symm,
    ← W.readIdentity μ _ _ le_sup_right hC (le_inf hP (subIffLeSupRightLe p _ _)) inf_le_left, ← inf_assoc,
    inf_eq_left.2 hC, subMembershipIdentity_27 ρ ha hb q p,
    readEqRel_3 W le_sup_right le_sup_right (sup_le (inf_le_left.trans (bBoundSpanBoundLe q hU)) hP),
    ρ.M.relIdentity]
  have h := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add ENNReal.coe_ne_top hNeInProof, ENNReal.coe_toReal, ENNReal.coe_toReal] at h
  linarith

include ha in
theorem evalDistinctSubMembership :
    FiniteMassSubmoduleSystem.rank (M := W.N) (detNeZero_2 q fun i => evalDistinct W (a i)) = r.N (subMembership 0 fun _ => r₀) (subMembership 0 a) q := by
  have h := evalDistinctSubMembership_2 (b := Empty.elim) (hb := fun k => k.elim) (p := 0) (W := W) ha q
  rwa [topIdentity_7, inf_top_eq, Matrix.zero_mul, r.zero, NNReal.coe_zero, sub_zero] at h

include hb in
theorem subMembershipMatrix [DecidableEq μ] : FiniteMassSubmoduleSystem.rank (M := W.N) (mvPolynomialIffEval p fun k => cardEqLinearMap W (b k)) =
    r.N (subMembership 0 fun _ => r₀) (subMembership 0 fun _ => c₀) (1 : Matrix μ μ ℚ) -
      r.N (subMembership 0 b) (subMembership 0 fun _ => c₀) p := by
  have h := evalDistinctSubMembership_2 (a := fun _ : μ => c₀) (ha := fun _ => leRfl_13 c₀) (hb := hb)
    (q := 1) (p := p) (W := W)
  rwa [evalDistinctEqTop, matrixIdentity_65, matrixIdentity_109, TagReadTheory.subEqTop_3, top_inf_eq, Matrix.mul_one] at h
end readInProof

end ArithmeticProofFramework.FlatRealization.TagReadTheory
