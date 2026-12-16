module

public import P.Framework.PointHyperplaneModels.ModelAxioms.UltrafilterActAppClsData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.BiInfCongrLeRecTheory
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {G : Type} [Group G]
theorem iciMemHyperfilter (n : ℕ) : Set.Ici n ∈ hyperfilter ℕ :=
  mem_hyperfilter_of_finite_compl (by simp [Set.finite_Iio n])

section LaxHom
variable {O : ℕ → FamIsClosedIInterData K G} (d : ∀ n, ZModSubAppLeComapData (O n).a (O (n + 1)).a)
def isHomogeneousEqMatrix {n m : ℕ} (h : n ≤ m) : ZModSubAppLeComapData (O n).a (O m).a :=
  Nat.leRec (motive := fun m _ => ZModSubAppLeComapData (O n).a (O m).a) (SubAppZModLeComapData.reflImpl _).valueNonnegPolynomialLe
    (fun k _ D => D.trans (d k)) h
theorem leReflEqX (n : ℕ) (x) : (isHomogeneousEqMatrix d (le_refl n)).linearMapIff x = x := by
  simp [isHomogeneousEqMatrix, Nat.leRec_self]
theorem leSuccIdentity_3 {n m : ℕ} (h : n ≤ m) (x) :
    (isHomogeneousEqMatrix d (h.trans m.le_succ)).linearMapIff x = (d m).linearMapIff ((isHomogeneousEqMatrix d h).linearMapIff x) := by
  simp only [isHomogeneousEqMatrix, Nat.leRec_succ _ _ h]; rfl
theorem leInductionBaseEq {n : ℕ} {x : ∀ m, (O m).M.F} (hx : ∀ m ≥ n, x (m + 1) = (d m).linearMapIff (x m)) {m : ℕ}
    (h : n ≤ m) : x m = (isHomogeneousEqMatrix d h).linearMapIff (x n) := by
  induction m, h using Nat.le_induction with
  | base => rw [leReflEqX]
  | succ m h ih => rw [leSuccIdentity_3, hx m h, ih]
theorem leSuccIdentity {n m : ℕ} (h : n + 1 ≤ m) (x) :
    (isHomogeneousEqMatrix d (n.le_succ.trans h)).linearMapIff x = (isHomogeneousEqMatrix d h).linearMapIff ((d n).linearMapIff x) := by
  induction m, h using Nat.le_induction with
  | base => rw [leSuccIdentity_3 d le_rfl, leReflEqX, leReflEqX]
  | succ m h ih => rw [leSuccIdentity_3 d (n.le_succ.trans h), leSuccIdentity_3 d h, ih]

end LaxHom

theorem evalEqTotalDegree (O : ℕ → FamIsClosedIInterData K G) (d : ∀ n, ZModSubAppLeComapData (O n).a (O (n + 1)).a) :
    ∃ (Ω : FamIsClosedIInterData K G) (l : ∀ n, ZModSubAppLeComapData (O n).a Ω.a),
      (∀ n x, (l (n + 1)).linearMapIff ((d n).linearMapIff x) = (l n).linearMapIff x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).linearMapIff (x m) ∧ y (m + 1) = (d m).linearMapIff (y m) ∧ conePairing (x m) (y m) = t) →
        conePairing ((l n).linearMapIff (x n)) ((l n).linearMapIff (y n)) = t := by
  obtain ⟨Ω, ⟨U⟩⟩ := existsOfForallSubgroup (hyperfilter ℕ) O
  choose l hl using fun n => U.valuationPrimesEqLim_2 (iciMemHyperfilter n) fun m hm => isHomogeneousEqMatrix d (Set.mem_Ici.1 hm)
  refine ⟨Ω, l, fun n x => ?_, fun n x y t h => ?_⟩
  · let z : ∀ m, (O m).M.F := fun m => if hm : n ≤ m then (isHomogeneousEqMatrix d hm).linearMapIff x else 0
    rw [(hl n x z fun m hm => dite_eq_left hm).2, (hl (n + 1) _ z fun m hm => ?_).2]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (leSuccIdentity d hm x)
  · obtain ⟨matrixAddBoundGt, hx⟩ := hl n (x n) x fun m hm => leInductionBaseEq d (fun k hk => (h k hk).1) hm
    obtain ⟨ty, hy⟩ := hl n (y n) y fun m hm => leInductionBaseEq d (fun k hk => (h k hk).2.1) hm
    rw [hx, hy]
    refine tendsto_nhds_unique (U.toLieFinrankCondition.tendstoGtLim (fun m => (O m).one) matrixAddBoundGt ty)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [iciMemHyperfilter n] with m hm using ((h m hm).2.2).symm

section Ext
variable {S : ℕ → MetricSpaceCountablePolynomialDep K G} (E : ∀ n, Ext (S n) (S (n + 1)))
def extInProof_118 {n m : ℕ} (h : n ≤ m) : Ext (S n) (S m) :=
  Nat.leRec (motive := fun m _ => Ext (S n) (S m)) (Ext.reflImpl _) (fun k _ D => D.trans (E k)) h
theorem leReflEqExt (n : ℕ) : extInProof_118 E (le_refl n) = Ext.reflImpl _ := by
  simp [extInProof_118, Nat.leRec_self]
theorem leSuccIdentity_4 {n m : ℕ} (h : n ≤ m) :
    extInProof_118 E (h.trans m.le_succ) = (extInProof_118 E h).trans (E m) := by
  simp only [extInProof_118, Nat.leRec_succ _ _ h]
theorem leSuccIdentity_2 {n m : ℕ} (h : n + 1 ≤ m) :
    extInProof_118 E (n.le_succ.trans h) = (E n).trans (extInProof_118 E h) := by
  induction m, h using Nat.le_induction with
  | base => rw [leSuccIdentity_4 E le_rfl, leReflEqExt, leReflEqExt]; rfl
  | succ m h ih => rw [leSuccIdentity_4 E (n.le_succ.trans h), leSuccIdentity_4 E h, ih]; rfl

end Ext

theorem extEqApp (S : ℕ → MetricSpaceCountablePolynomialDep K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : MetricSpaceCountablePolynomialDep K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A,
        (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A := by
  obtain ⟨P, ⟨U⟩⟩ := existsOfForallSubgroup (hyperfilter ℕ) fun n => (S n).src
  obtain ⟨P', ⟨U'⟩⟩ := existsOfForallSubgroup (hyperfilter ℕ) fun n => (S n).tgt
  obtain ⟨D, hgr, hfil⟩ :=
    U.toLieFinrankCondition.limIdentity_11 (fun n => (S n).src.one) U'.toLieFinrankCondition fun n => (S n).d.toLaxHom
  have zMod_5 : ∀ g ι [Fintype ι] A,
      D.app ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.app ι A) := by
    intro g ι _ A
    obtain ⟨B, rfl⟩ := U.surj ι A
    rw [U.act, hgr, hgr, U'.act]
    exact congrArg _ (funext fun n => (S n).d.zMod_5 g ι (B n))
  let T : MetricSpaceCountablePolynomialDep K G := ⟨P, P', { D with zMod_5 }⟩
  choose J hJImpl using fun n => U.subEqLim (iciMemHyperfilter n) fun m hm => (extInProof_118 E hm).i
  choose J' hJ' using fun n => U'.subEqLim (iciMemHyperfilter n) fun m hm => (extInProof_118 E hm).i'
  refine ⟨T, fun n => ⟨J n, J' n, fun x => ?_⟩, fun n => ⟨fun ι _ A => ?_, fun ι _ A => ?_⟩⟩
  · let y : ∀ m, (S m).src.M.F := fun m => if hm : n ≤ m then (extInProof_118 E hm).i.linearMapIff x else 0
    obtain ⟨ty, hy⟩ := (hJImpl n).2 x y fun m hm => dite_eq_left hm
    refine (congrArg D.mapFiltration hy).trans ((hfil y ty).trans ((hJ' n).2 _ _ fun m hm => ?_).2.symm)
    exact (congrArg _ (dite_eq_left hm)).trans ((extInProof_118 E hm).comm x)
  · rw [(hJImpl n).1 ι A _ fun m hm => dite_eq_left (c := n ≤ m) (e := fun _ => ⊤) hm,
      (hJImpl (n + 1)).1 ι _ _ fun m hm => ?_]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (by rw [leSuccIdentity_2]; rfl)
  · rw [(hJ' n).1 ι A _ fun m hm => dite_eq_left (c := n ≤ m) (e := fun _ => ⊤) hm,
      (hJ' (n + 1)).1 ι _ _ fun m hm => ?_]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (by rw [leSuccIdentity_2]; rfl)

end ArithmeticProofFramework.ResidueGeometry.BiInfCongrLeRecTheory
