module

public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.HcolsMatrix
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Reindex
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.AppIdentity
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RelIdentity
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.KroneckerMapTagTheory
open SubmoduleSystem SubmoduleSystem.Sub

section lattice
variable (M : MeasuredSubmoduleSystem.{0} ℚ) {σ : Type} [Fintype σ] (K : M.toSubmoduleSystem.Sub σ)

def relToReal_2 (X : M.toSubmoduleSystem.Sub σ) : ℝ := (M.rel X K).toReal

variable {M K} {T X Y : M.toSubmoduleSystem.Sub σ}

theorem eNNRealToRealMonoLe_2 (h : X ≤ Y) (hY : M.rel Y K ≠ ∞) : relToReal_2 M K X ≤ relToReal_2 M K Y :=
  ENNReal.toReal_mono hY (M.relBound_3 h K)

theorem addIdentity_205 (hT : M.rel T K ≠ ∞) (hX : K ≤ X) (hY : K ≤ Y) (hX' : X ≤ T) (hY' : Y ≤ T) :
    relToReal_2 M K (X ⊓ Y) = relToReal_2 M K X + relToReal_2 M K Y - relToReal_2 M K (X ⊔ Y) := by
  have hf : ∀ {Z}, Z ≤ T → M.rel Z K ≠ ∞ := fun h => ne_top_of_le_ne_top hT (M.relBound_3 h K)
  have e := congrArg ENNReal.toReal (M.relIdentity_5 hX hY)
  rw [sup_idem, inf_idem, ENNReal.toReal_add (hf hX') (hf hY'),
    ENNReal.toReal_add (hf (sup_le hX' hY')) (hf (inf_le_left.trans hX'))] at e
  unfold relToReal_2; linarith

theorem addBound_145 {a b c d : M.toSubmoduleSystem.Sub σ} (ha : K ≤ a) (hb : K ≤ b) (hc : K ≤ c) (hd : K ≤ d)
    (hT : M.rel ((a ⊔ b) ⊔ (c ⊔ d)) K ≠ ∞) :
    relToReal_2 M K (a ⊓ c) + relToReal_2 M K (b ⊓ d) - relToReal_2 M K ((a ⊔ b) ⊓ (c ⊔ d)) ≤
      relToReal_2 M K (a ⊓ d) := by
  have hf : ∀ {Z}, Z ≤ (a ⊔ b) ⊔ (c ⊔ d) → M.rel Z K ≠ ∞ :=
    fun h => ne_top_of_le_ne_top hT (M.relBound_3 h K)
  have h1 := eNNRealToRealMonoLe_2 (inf_le_inf inf_le_left inf_le_right : (a ⊓ c) ⊓ (b ⊓ d) ≤ a ⊓ d)
    (hf (inf_le_left.trans (le_sup_left.trans le_sup_left)))
  have h2 := eNNRealToRealMonoLe_2 (sup_le (inf_le_inf le_sup_left le_sup_left)
    (inf_le_inf le_sup_right le_sup_right) : (a ⊓ c) ⊔ (b ⊓ d) ≤ (a ⊔ b) ⊓ (c ⊔ d))
    (hf (inf_le_left.trans le_sup_left))
  rw [addIdentity_205 (hf (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
    (inf_le_right.trans (le_sup_right.trans le_sup_right)))) (le_inf ha hc) (le_inf hb hd)
    le_sup_left le_sup_right] at h1
  linarith
end lattice

section detNeZero_2
variable {M : SubmoduleSystem.{0} ℚ} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem scalarColumnImageBound (v : σ → ℚ) (U : M.Sub Unit) : columnImage v U ≤ pow σ U := by
  have := arithmeticActionSumMemLe (M := M) (Matrix.of fun (i : σ) (_ : Unit) => v i) U
  rwa [nIdentity] at this

theorem matrixIdentity_109 [DecidableEq σ] (K : M.Sub Unit) :
    mvPolynomialIffEval (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  rw [powEqENNReal]; unfold mvPolynomialIffEval
  refine Finset.inf_congr rfl fun i _ => ?_
  congr 1; ext _ m; simp [selImpl, Matrix.one_apply, eq_comm]

end detNeZero_2

section span
variable {C R : Type} [Preorder C] [Preorder R] {r : PreorderMatrixColTagData C R} (ρ : PreorderSubMonotoneTagData r) (k : R)
  {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ]

def isUnitGtElim (a : ι → C) (v : Matrix σ ι ℚ) : ρ.Sub σ := detNeZero_2 v (ρ.U ∘ a) ⊔ pow σ (ρ.K k)

theorem sumRangeLe (a : ι → C) (v : Matrix σ ι ℚ) : pow σ (ρ.K k) ≤ isUnitGtElim ρ k a v := le_sup_right

theorem scalarColumnImageBound_2 (a : ι → C) (v : Matrix σ ι ℚ) (i : ι) :
    columnImage (fun m => v m i) (ρ.U (a i)) ≤ isUnitGtElim ρ k a v :=
  le_sup_of_le_left (le_sup (f := fun i => columnImage (fun m => v m i) ((ρ.U ∘ a) i)) (mem_univ i))

theorem atomBound {a : ι → C} {v : Matrix σ ι ℚ} {T : ρ.Sub σ} (hK : pow σ (ρ.K k) ≤ T)
    (h : ∀ i, columnImage (fun m => v m i) (ρ.U (a i)) ≤ T) : isUnitGtElim ρ k a v ≤ T :=
  sup_le (Finset.sup_le fun i _ => h i) hK

theorem relIdentity_51 (a : ι → C) (v : Matrix σ ι ℚ) :
    ρ.M.rel (isUnitGtElim ρ k a v) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a v := by
  classical
  have := ρ.rel_eq a (fun _ : σ => k) 1 v
  rw [Matrix.one_mul] at this
  rw [isUnitGtElim, ρ.M.relIdentity, ← matrixIdentity_109]; exact this

theorem relDistinct_11 (a : ι → C) (v : Matrix σ ι ℚ) :
    ρ.M.rel (isUnitGtElim ρ k a v) (pow σ (ρ.K k)) ≠ ∞ := by
  rw [relIdentity_51]; exact ENNReal.coe_ne_top

theorem eNNRealToRealGt (a : ι → C) (v : Matrix σ ι ℚ) :
    relToReal_2 ρ.M.toMeasuredSubmoduleSystem (pow σ (ρ.K k)) (isUnitGtElim ρ k a v) = r.N (fun _ : σ => k) a v := by
  rw [relToReal_2, relIdentity_51, ENNReal.coe_toReal]

theorem matrixEqInl (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    isUnitGtElim ρ k (Sum.elim a a') (Matrix.fromCols v v') = isUnitGtElim ρ k a v ⊔ isUnitGtElim ρ k a' v' := by
  rw [isUnitGtElim, isUnitGtElim, isUnitGtElim, Sum.comp_elim, PreorderBlockTheory.matrixIdentity_68, sup_sup_distrib_right]

theorem elimIdentity_28 (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    relToReal_2 ρ.M.toMeasuredSubmoduleSystem (pow σ (ρ.K k)) (isUnitGtElim ρ k a v ⊓ isUnitGtElim ρ k a' v') =
      r.N (fun _ : σ => k) a v + r.N (fun _ : σ => k) a' v' -
        r.N (fun _ : σ => k) (Sum.elim a a') (Matrix.fromCols v v') := by
  have hT := matrixEqInl ρ k a a' v v'
  rw [addIdentity_205 (relDistinct_11 ρ k _ _) (sumRangeLe ρ k a v) (sumRangeLe ρ k a' v')
    (hT ▸ le_sup_left) (hT ▸ le_sup_right), ← hT, eNNRealToRealGt, eNNRealToRealGt, eNNRealToRealGt]

theorem matrixIdentity_133 [DecidableEq σ] (c : C) :
    isUnitGtElim ρ k (fun _ : σ => c) 1 = pow σ (ρ.U c ⊔ ρ.K k) := by
  show detNeZero_2 1 (fun _ => ρ.U c) ⊔ _ = _
  rw [PreorderBlockTheory.matrixIdentity_65, matrixIdentity_109, leAntisymmSupLeEq]
end span

theorem cardIdentity_54 {C R : Type} [Preorder C] [Preorder R] (r : PreorderMatrixColTagData C R) (k : R) (c : C)
    (σ : Type) [Fintype σ] [DecidableEq σ] :
    (r.N (fun _ : σ => k) (fun _ : σ => c) 1 : ℝ) = Fintype.card σ * r.ackMembership k c := by
  obtain ⟨ρ⟩ := r.hcolsMatrix
  have e : ∀ (τ : Type) [Fintype τ] [DecidableEq τ], (r.N (fun _ : τ => k) (fun _ : τ => c) 1 : ℝ) =
      Fintype.card τ * (ρ.M.rel (ρ.U c ⊔ ρ.K k) (ρ.K k)).toReal := by
    intro τ _ _
    rw [← ENNReal.coe_toReal, ← relIdentity_51 ρ k, matrixIdentity_133, ρ.M.relEqCard, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
  rw [e σ, PreorderMatrixColTagData.ackMembership, e Unit, Fintype.card_unit, Nat.cast_one, one_mul]

section supportLeCard
variable {C C' R : Type} {r : CardMonoCondition (C × C') R} (ρ : PreorderSubMonotoneTagData r) (k : Tag R)
  {ι κ ι' κ' σ σ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype σ]
  [Fintype σ']

def supportLeCard (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    ρ.Sub (σ × σ') :=
  isUnitGtElim ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v')

theorem leSupRightLe_3 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    pow (σ × σ') (ρ.K k) ≤ supportLeCard ρ k a v a' v' := sumRangeLe ρ k _ _

theorem scalarColumnImageBound_9 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ)
    (i : ι) (j : ι') :
    columnImage (fun m : σ × σ' => v m.1 i * v' m.2 j) (ρ.U ((a i).mul (a' j))) ≤ supportLeCard ρ k a v a' v' :=
  scalarColumnImageBound_2 ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') (i, j)

theorem elimIdentity_22 (a : ι → Tag C) (b : κ → Tag C) (v : Matrix σ ι ℚ) (w : Matrix σ κ ℚ)
    (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    supportLeCard ρ k a v a' v' ⊔ supportLeCard ρ k b w a' v' =
      supportLeCard ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' := by
  apply le_antisymm (sup_le ?_ ?_) (atomBound ρ k ((leSupRightLe_3 ρ k a v a' v').trans le_sup_left) ?_)
  · exact atomBound ρ k (leSupRightLe_3 ρ k _ (Matrix.fromCols v w) a' v') fun i =>
      scalarColumnImageBound_9 ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inl i.1) i.2
  · exact atomBound ρ k (leSupRightLe_3 ρ k _ (Matrix.fromCols v w) a' v') fun i =>
      scalarColumnImageBound_9 ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inr i.1) i.2
  rintro ⟨i | i, j⟩
  · exact le_sup_of_le_left (scalarColumnImageBound_9 ρ k a v a' v' i j)
  · exact le_sup_of_le_right (scalarColumnImageBound_9 ρ k b w a' v' i j)

theorem elimIdentity_25 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (b' : κ' → Tag C')
    (v' : Matrix σ' ι' ℚ) (w' : Matrix σ' κ' ℚ) :
    supportLeCard ρ k a v a' v' ⊔ supportLeCard ρ k a v b' w' =
      supportLeCard ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') := by
  apply le_antisymm (sup_le ?_ ?_) (atomBound ρ k ((leSupRightLe_3 ρ k a v a' v').trans le_sup_left) ?_)
  · exact atomBound ρ k (leSupRightLe_3 ρ k a v _ (Matrix.fromCols v' w')) fun i =>
      scalarColumnImageBound_9 ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inl i.2)
  · exact atomBound ρ k (leSupRightLe_3 ρ k a v _ (Matrix.fromCols v' w')) fun i =>
      scalarColumnImageBound_9 ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inr i.2)
  rintro ⟨i, j | j⟩
  · exact le_sup_of_le_left (scalarColumnImageBound_9 ρ k a v a' v' i j)
  · exact le_sup_of_le_right (scalarColumnImageBound_9 ρ k a v b' w' i j)
end supportLeCard

theorem elimLeAdd {C R : Type} (r : CardMonoCondition C R) (k : Tag R) {c₀ : C} (hc : ∀ c, r.TagMatrixCondition c c₀)
    {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ] (a : ι → C) (v : Matrix σ ι ℚ) {c : ℝ}
    (h0 : 0 ≤ c) :
    (r.N (fun _ : σ => k) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : σ => ⟨c₀, 0⟩)
        (Matrix.fromCols v 1) : ℝ) +
        r.N (fun _ : σ => k) (fun i => ⟨a i, 0⟩) v ≤
      r.N (fun _ : σ => k) (fun i => ⟨a i, c⟩) v +
        r.N (fun _ : σ => k) (fun _ : σ => ⟨c₀, 0⟩) 1 := by
  obtain ⟨ρ⟩ := r.hcolsMatrix
  have hl : ρ.low (fun _ : Unit => k) = ρ.K k := by simp [PreorderSubMonotoneTagData.low]
  have hX : isUnitGtElim ρ k (fun i => (⟨a i, 0⟩ : Tag C)) v ≤ isUnitGtElim ρ k (fun i => ⟨a i, c⟩) v :=
    atomBound ρ k (sumRangeLe ρ k _ _) fun i =>
      (scalarColumnImageInclusion _ (ρ.monotoneInProof_7 (show (⟨a i, 0⟩ : Tag C) ≤ ⟨a i, c⟩ from ⟨rfl, h0⟩))).trans
        (scalarColumnImageBound_2 ρ k (fun i => ⟨a i, c⟩) v i)
  have hY : isUnitGtElim ρ k (fun i => (⟨a i, 0⟩ : Tag C)) v ≤ isUnitGtElim ρ k (fun _ : σ => ⟨c₀, 0⟩) 1 := by
    refine atomBound ρ k (sumRangeLe ρ k _ _) fun i => ?_
    rw [matrixIdentity_133]
    exact (scalarColumnImageBound _ _).trans (spanBound_2 (hl ▸ ρ.lowBound_2 (hc (a i)) 0 (fun _ : Unit => k)))
  have h := eNNRealToRealMonoLe_2 (le_inf hX hY) (ne_top_of_le_ne_top (relDistinct_11 ρ k _ v)
    (ρ.M.relBound_3 inf_le_left _))
  rw [eNNRealToRealGt, elimIdentity_28] at h
  linarith

end ArithmeticProofFramework.FlatRealization.KroneckerMapTagTheory
