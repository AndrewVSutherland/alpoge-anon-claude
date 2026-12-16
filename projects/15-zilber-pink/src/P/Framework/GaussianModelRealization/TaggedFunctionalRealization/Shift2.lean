module
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ShiftPreorder
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.DepCondition
open SubmoduleSystem SubmoduleSystem.Sub
universe u
variable {R : Type} [CommRing R] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

section PP
variable {M : SubmoduleSystem.{u} R}

theorem univIdentity_12 (U : M.Sub Unit) :
    U.pow ι = Finset.univ.sup fun j : ι => U.map (matrixInProof_76 R fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm ?_ (Finset.sup_le fun j _ => by
    simpa only [nIdentity] using arithmeticActionSumMemLe (matrixInProof_76 R fun _ : Unit => j).transpose U)
  have h : U.pow ι ≤ Finset.univ.inf fun j : ι => U.comap (matrixInProof_76 R fun _ : Unit => j) :=
    fun x hx => infIff.2 fun j _ => comapSubmoduleIff_4.2 (aevalMemSubmodule_3.1 hx j)
  exact h.trans (univLeB _ _ (matrixEqOne_16 R ι) fun j =>
    Finset.le_sup (f := fun j : ι => U.map (matrixInProof_76 R fun _ : Unit => j).transpose) (Finset.mem_univ j))

theorem directSumSubmodulesEqMatrix [DecidableEq ι] [DecidableEq κ] (A : M.Sub ι) (B : M.Sub κ) :
    A.directSum B = A.map (Matrix.fromRows 1 0) ⊔ B.map (Matrix.fromRows 0 1) := by
  rw [← directSumSubmodulesIdentity, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, Sub.matrixEqS]

theorem matrixEqInl (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    isUnitGtElim (Matrix.fromCols v v') U = isUnitGtElim v (fun i => U (.inl i)) ⊔ isUnitGtElim v' fun i => U (.inr i) := by
  delta Sub.isUnitGtElim
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem unfoldUniv (v : Matrix ι κ R) (U V : κ → M.Sub Unit) :
    (isUnitGtElim v fun i => U i ⊔ V i) = isUnitGtElim v U ⊔ isUnitGtElim v V := by
  delta Sub.isUnitGtElim
  simp only [columnImage, Sub.subDirectSumSubmodules]
  exact Finset.sup_sup (f := fun i => (U i).map (Matrix.of fun j (_ : Unit) => v j i))
    (g := fun i => (V i).map (Matrix.of fun j (_ : Unit) => v j i))

theorem scalarColumnImageBound (v : ι → R) (U : M.Sub Unit) : U.columnImage v ≤ U.pow ι := by
  have h := arithmeticActionSumMemLe (Matrix.of fun i (_ : Unit) => v i) U
  rwa [nIdentity] at h

omit [Fintype ι] in
theorem matrixIff_17 [DecidableEq ι] {v : Matrix ι κ R} : ValuationSubringFintyCondition v ↔ ∃ s : Matrix κ ι R, v * s = 1 :=
  exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => by rw [h, Matrix.one_apply]; congr,
    fun h j j' => by rw [h, Matrix.one_apply]; congr⟩

theorem matrixFromCols [DecidableEq ι] (t : Matrix ι κ R) : ValuationSubringFintyCondition (Matrix.fromCols t (1 : Matrix ι ι R)) :=
  matrixIff_17.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩
end PP

variable {N : LatticeSystem.{u} R}

theorem relDistinct (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := LatticeSystem.relDistinct A B

private theorem relNonneg_5 (A B : N.L ι) : 0 ≤ RealValuedLattice.rel A B :=
  sub_nonneg.2 (RealValuedLattice.strict.monotone inf_le_left)

theorem relIdentity_4 (A B : N.L ι) : (N.rel A.1 B.1).toReal = RealValuedLattice.rel A B := by
  rw [LatticeSystem.relEqENNReal_2, ENNReal.toReal_ofReal (relNonneg_5 A B)]

theorem eNNRealEqRel_2 (A B : N.L ι) : ENNReal.ofReal (RealValuedLattice.rankDistance A B) = N.rel A.1 B.1 + N.rel B.1 A.1 := by
  rw [LatticeSystem.relEqENNReal_2, LatticeSystem.relEqENNReal_2, ← ENNReal.ofReal_add (relNonneg_5 A B) (relNonneg_5 B A)]
  congr 1
  have := RealValuedLattice.val_sup_add_val_inf A B
  simp only [RealValuedLattice.rankDistance, RealValuedLattice.rel, inf_comm B A]
  linarith

theorem existsLimSig (a : ℕ → N.L ι)
    (h : ∀ ε > (0 : ℝ≥0∞), ∃ k, ∀ m ≥ k, ∀ n ≥ k, N.rel (a m).1 (a n).1 + N.rel (a n).1 (a m).1 < ε) :
    ∃ b : N.L ι, Tendsto (fun n => N.rel (a n).1 b.1 + N.rel b.1 (a n).1) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := N.complete.existsLimSig (fun n => (a n).1) fun ε hε => (h ε hε).imp
    fun _ hk m hm n hn => (le_self_add).trans (hk m hm n hn).le
  exact ⟨⟨B, N.closed _ B (fun n => (a n).2) hB⟩, hB⟩

theorem valuationSubringEqS {a : ℕ → N.toSubmoduleSystem.Sub ι} (ha : ∀ n, a n ∈ N.L ι) (anti : Antitone a) (c : N.L ι)
    (hc : ∀ n, c.1 ≤ a n) : ∃ b ∈ N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.rel (a n) b) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := N.complete.down a anti (ne_top_of_le_ne_top (LatticeSystem.relDistinct ⟨a 0, ha 0⟩ c)
    (iSup_le fun n => N.relBound _ (hc n)))
  exact ⟨B, N.closed a B ha (by simpa only [h0, add_zero] using hB), fun n => N.strict (h0 n), hB⟩

theorem shiftEqA (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, zero_add])

def shiftInProof (N : LatticeSystem.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.L ι := N.shift (-φ) ι ⟨_, N.pow_mem ι⟩

@[simp] theorem shiftIdentity_11 (φ : ℝ) : (shiftInProof N φ ι).1 = N.subInProof_45 φ ι := rfl

theorem shiftMem (φ : ℝ) : N.subInProof_45 φ ι ∈ N.L ι := (shiftInProof N φ ι).2

theorem negZeroEq : N.subInProof_45 0 ι = N.o.pow ι := by
  delta LatticeSystem.subInProof_45
  rw [neg_zero, shiftEqA]

theorem shiftIdentity_20 (s φ : ℝ) : N.shift s ι (shiftInProof N φ ι) = shiftInProof N (φ - s) ι := by
  rw [shiftInProof, shiftInProof, ← N.shift_add, show s + -φ = -(φ - s) by ring]

theorem antitoneGt : Antitone fun φ => N.subInProof_45 φ ι := fun φ φ' h => by
  have e : N.shift (-φ) ι ⟨_, N.pow_mem ι⟩ = N.shift (-φ') ι (N.shift (φ' - φ) ι ⟨_, N.pow_mem ι⟩) := by
    rw [← N.shift_add, show -φ' + (φ' - φ) = -φ by ring]
  show (N.shift (-φ') ι ⟨_, N.pow_mem ι⟩).1 ≤ (N.shift (-φ) ι ⟨_, N.pow_mem ι⟩).1
  rw [e]
  exact (N.shift (-φ') ι).monotone (N.pow_le_shift_and_rel_eq _ ι (sub_nonneg.2 h)).1

theorem shiftIdentitySupEqRightLe (t : Matrix κ ι R) (φ : ℝ) : (N.subInProof_45 φ ι).map t ≤ N.subInProof_45 φ κ := by
  have h := N.shift_map_sup (-φ) t ⟨_, N.pow_mem ι⟩ ⟨_, N.pow_mem κ⟩
  simp only [sup_eq_right.2 (arithmeticActionSumMemLe t N.o)] at h
  delta LatticeSystem.subInProof_45
  rw [h]
  exact le_sup_left

theorem leAntisymmUnivIdentityEq (φ : ℝ) : (N.subInProof_45 φ Unit).pow ι = N.subInProof_45 φ ι := by
  refine le_antisymm ?_ fun x hx => aevalMemSubmodule_3.2 fun j => ?_
  · rw [univIdentity_12]
    exact Finset.sup_le fun j _ => shiftIdentitySupEqRightLe _ φ
  · have := shiftIdentitySupEqRightLe (matrixInProof_76 R fun _ : Unit => j) φ ⟨x, hx, rfl⟩
    rwa [arithmeticActionIdentity_19] at this

theorem shiftIdentity_10 (s φ : ℝ) (A : N.L ι) :
    (N.shift s ι (A ⊔ shiftInProof N φ ι)).1 = (N.shift s ι A).1 ⊔ N.subInProof_45 (φ - s) ι := by
  rw [(N.shift s ι).map_sup, Sublattice.coe_sup, shiftIdentity_20, shiftIdentity_11]

end ArithmeticProofFramework.DepCondition
