module
public import P.BoxTileEstimates.TiledBoxFamilies.TilesLeOne
public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.ResidueBoxProfiles.RationalPointProperty.CoeffConditionGtCard

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MeanFixTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxDepthTheory

section ClsPrimesCondition

variable {Pl rInProof_4 σ : Type} (e : InjectiveElimCondition Pl rInProof_4 σ)

def CardSubmoduleCondition_3 (q : σ → ℕ) : Pl ⊕ rInProof_4 → Type
  | Sum.inl π => Box fun i : Fin 2 => q (inlInProof_15 e π i)
  | Sum.inr i => ZMod (q (e (Sum.inr i)))

instance CardSubmoduleCondition_3.instFintypeInProof_3 (q : σ → ℕ) [∀ α, NeZero (q α)] : ∀ x, Fintype (CardSubmoduleCondition_3 e q x)
  | Sum.inl _ => inferInstanceAs (Fintype (Box _))
  | Sum.inr _ => inferInstanceAs (Fintype (ZMod _))

def split (q : σ → ℕ) (X : Box q) : ∀ x, CardSubmoduleCondition_3 e q x
  | Sum.inl π => fun i => X (inlInProof_15 e π i)
  | Sum.inr i => X (e (Sum.inr i))

private theorem injectiveInProof_25 (q : σ → ℕ) : Function.Injective (split e q) := by
  intro X X' h
  funext α
  obtain ⟨y, rfl⟩ := e.surjective α
  rcases y with ⟨π, i⟩ | i
  · have h1 : (fun i => X (inlInProof_15 e π i)) = fun i => X' (inlInProof_15 e π i) := congrFun h (Sum.inl π)
    exact congrFun h1 i
  · exact congrFun h (Sum.inr i)

private theorem cardEqElim (q : σ → ℕ) [∀ α, NeZero (q α)] (x : Pl ⊕ rInProof_4) :
    Fintype.card (CardSubmoduleCondition_3 e q x) =
      Sum.elim (fun π => ∏ i : Fin 2, q (inlInProof_15 e π i)) (fun i => q (e (Sum.inr i))) x := by
  rcases x with π | i
  · show Fintype.card (Box fun i : Fin 2 => q (inlInProof_15 e π i)) = _
    simp [Fintype.card_pi, ZMod.card]
  · show Fintype.card (ZMod (q (e (Sum.inr i)))) = _
    simp [ZMod.card]

theorem bijectiveInProof_7 [Fintype σ] [Fintype Pl] [Fintype rInProof_4] [DecidableEq (Pl ⊕ rInProof_4)] (q : σ → ℕ)
    [∀ α, NeZero (q α)] : Function.Bijective (split e q) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨injectiveInProof_25 e q, ?_⟩
  rw [Fintype.card_pi, Fintype.card_pi]
  simp only [cardEqElim, ZMod.card]
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
  rfl

theorem zModGt_3 [Fintype σ] [DecidableEq σ] [Fintype Pl] [Fintype rInProof_4] [DecidableEq (Pl ⊕ rInProof_4)] (q : σ → ℕ)
    [∀ α, NeZero (q α)] {X : MixedSampleSpace → Box q} (hX : IsUniformLocal X) : IsUniformLocal fun o => split e q (X o) :=
  ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hX (Equiv.ofBijective _ (bijectiveInProof_7 e q))

end ClsPrimesCondition

section RangeCondition_2

variable {Pl rInProof_4 σ : Type} (e : InjectiveElimCondition Pl rInProof_4 σ)

private theorem aEqB_156 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {A B : w.A.M.F} (hA : conePairing A A = conePairing A B) (hB : conePairing B A = conePairing B B) :
    A = B := by
  have h1 : conePairing A B = conePairing B A := by unfold conePairing; rw [dist_comm]; ring
  have hIntegrableGtMul_2 : conePairing A A = radius A ^ 2 := by unfold conePairing; simp
  have htargetInProof : conePairing B B = radius B ^ 2 := by unfold conePairing; simp
  have hAB : conePairing A B = (radius A ^ 2 + radius B ^ 2 - dist A B ^ 2) / 2 := rfl
  have hd : dist A B ^ 2 = 0 := by nlinarith
  exact dist_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hd)

private theorem spanMembership {w : ZeroFreeHalfPlane.PairMemDomUpperData} {K : Set w.A.M.F} (hK : SmulBoxMatrixInfixlData K) {ι : Type} (s : Finset ι)
    (u : ι → w.A.M.F) (hu : ∀ i ∈ s, u i ∈ K) : boxSum s u ∈ K := by
  unfold boxSum
  have key : ∀ l : List ι, (∀ i ∈ l, u i ∈ K) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => intro _; exact hK.zero
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact hK.box _ (h a (by simp)) _ (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.mp hi)

private theorem emptyEqInl {Q : σ → ℕ} (u : ℤ) (Y : Box Q) (π : Pl) (i : Fin 2) :
    (emptyInProof.mvPolynomialDvdAeval u (fun i => Y (inlInProof_15 e π i)) i : ZMod (Q (inlInProof_15 e π i))) =
      e.mvPolynomialDvdAeval u Y (inlInProof_15 e π i) := by
  show emptyInProof.boxInProof_10 u (fun i => Y (inlInProof_15 e π i)) i = e.boxInProof_10 u Y (e (Sum.inl (π, i)))
  unfold InjectiveElimCondition.boxInProof_10
  rw [e.symm_apply_apply]
  fin_cases i
  · rfl
  · rfl

private theorem notInr_2 (i : rInProof_4) : ¬ e.LimitsPullbackCondition (e (Sum.inr i)) := by
  rintro ⟨π, h⟩
  have := e.injective h
  simp at this

end RangeCondition_2

section boxInProof_38


variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ]
  [DecidableEq (Pl ⊕ rInProof_4)] (e : InjectiveElimCondition Pl rInProof_4 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)]

def evalEqUniv_2 (J : ∀ α, FamImpl w (ZMod (Q α))) (u : ℤ) : ∀ x, FamImpl w (CardSubmoduleCondition_3 e Q x)
  | Sum.inl π => famBox emptyInProof (fun i => J (inlInProof_15 e π i)) u
  | Sum.inr i => J (e (Sum.inr i))

theorem famBoxEqFam_3 (J : ∀ α, FamImpl w (ZMod (Q α))) (u : ℤ) (X : MixedSampleSpace → Box Q) (hX : IsUniformLocal X) :
    (famBox e J u).Y X = (FamImpl.productSubmodules (evalEqUniv_2 e J u)).Y fun o => split e Q (X o) := by
  set S : MixedSampleSpace → Box Q := fun o => e.mvPolynomialDvdAeval u (X o) with hSdef
  have hS : IsUniformLocal S := FamilyOperations.comapGt (e.submoduleCondition_3 u) X hX
  have hSc := (ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := fun α o => S o α)).mp hS
  set x : σ → w.A.M.F := fun α => (J α).Y fun o => S o α with hxdef
  have hN : ∀ α, IsPolarToInvariants (x α) ∧ IsFixedByStabilizer (fun o => S o α) (x α) := fun α =>
    ⟨matrixCondition_2 ((J α).mean _ (hSc.1 α)), (J α).fix _ (hSc.1 α)⟩
  obtain ⟨K, hK, hxK, -⟩ := ArithmeticProofFramework.ResidueGeometry.matrixConditionMembership hSc.2 hN
  set g : Pl ⊕ rInProof_4 → w.A.M.F :=
    Sum.elim (fun π => boxSum Finset.univ fun i : Fin 2 => x (inlInProof_15 e π i)) (fun i => x (e (Sum.inr i)))
    with hgdef
  have hL : (famBox e J u).Y X = boxSum Finset.univ x := rfl
  have hR : (FamImpl.productSubmodules (evalEqUniv_2 e J u)).Y (fun o => split e Q (X o)) = boxSum Finset.univ g := by
    show boxSum _ _ = boxSum _ _
    apply ArithmeticProofFramework.ResidueGeometry.spanIdentity
    intro y _
    rcases y with π | i
    · show boxSum Finset.univ (fun i : Fin 2 =>
          (J (inlInProof_15 e π i)).Y fun o => emptyInProof.mvPolynomialDvdAeval u (fun i => X o (inlInProof_15 e π i)) i) = _
      apply ArithmeticProofFramework.ResidueGeometry.spanIdentity
      intro i _
      show (J (inlInProof_15 e π i)).Y _ = (J (inlInProof_15 e π i)).Y _
      congr 1
      funext o
      exact emptyEqInl e u (X o) π i
    · show (J (e (Sum.inr i))).Y _ = (J (e (Sum.inr i))).Y _
      congr 1
      funext o
      exact (e.boxSurjectiveEq u (X o) _ (notInr_2 e i)).symm
  rw [hL, hR]
  have hToNatIdentity : ∀ y, g y ∈ K := by
    intro y
    rcases y with π | i
    · exact spanMembership hK _ _ fun i _ => hxK _
    · exact hxK _
  have hAK : boxSum Finset.univ x ∈ K := spanMembership hK _ _ fun i _ => hxK i
  have hBK : boxSum Finset.univ g ∈ K := spanMembership hK _ _ fun y _ => hToNatIdentity y
  have key : ∀ z ∈ K, conePairing z (boxSum Finset.univ x) = conePairing z (boxSum Finset.univ g) := by
    intro z hz
    rw [ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.matrixIdentity_40 hK hz (fun i _ => hxK i),
      ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.matrixIdentity_40 hK hz (fun y _ => hToNatIdentity y)]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    show _ = conePairing z (boxSum Finset.univ fun i : Fin 2 => x (inlInProof_15 e π i))
    rw [ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.matrixIdentity_40 hK hz (fun i _ => hxK _)]
    rfl
  exact aEqB_156 (key _ hAK) (key _ hBK)

theorem famBoxEqFam_2 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (J : ∀ α, FamImpl w (ZMod (Q α))) (X : MixedSampleSpace → Box Q) (hX : IsUniformLocal X) :
    (FamilyOperations.aevalEqAlgebraMap hν pt t R fun v => famBox e J (ν v)).Y X =
      (FamilyOperations.aevalEqAlgebraMap hν pt t R fun v => FamImpl.productSubmodules (evalEqUniv_2 e J (ν v))).Y fun o => split e Q (X o) := by
  show FamilyOperations.relationsInProof hν pt t R _ X = FamilyOperations.relationsInProof hν pt t R _ _
  unfold FamilyOperations.relationsInProof FamilyOperations.supportMonomialData_2
  simp only [famBoxEqFam_3 e J _ X hX]

theorem coeffConditionGtMul {sc : UltrafilterTendstoAtTopRepData} {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ)
    (x : Pl ⊕ rInProof_4) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hR : 2 * ((t : ℝ) * sc.G + 2) ≤ R) :
    FamilyOperations.CoeffCondition_3 (evalEqUniv_2 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u x) (R / t) (2 * sc.e) := by
  have he : 0 ≤ sc.e := sc.valuePos.le
  rcases x with π | i
  · have h := ArtinLSeries.BoxShearEstimates.ApproxBoxTheory.coeffConditionGtCard (fun i : Fin 2 => J (inlInProof_15 e π i))
      (emptyInProof.mvPolynomialDvdAeval u) (emptyInProof.submoduleCondition_3 u) ht (R := R) (by simpa using hR)
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h
    exact h
  · have hG : 0 ≤ (t : ℝ) * sc.G := mul_nonneg t.2 (by linarith [sc.tEqLeSelfPowLe, sc.maxBound])
    let g : ZMod (Q (e (Sum.inr i))) → Box fun _ : Unit => Q (e (Sum.inr i)) := fun z _ => z
    have hg : SubmoduleCondition_3 g := FamilyOperations.uniqueApplySymmApply (Equiv.funUnique Unit _).symm
    have h := ArtinLSeries.BoxShearEstimates.ApproxBoxTheory.coeffConditionGtCard (fun _ : Unit => J (e (Sum.inr i))) g hg ht (R := R)
      (by simp; linarith)
    intro X hX
    obtain ⟨v, hvImpl, hd⟩ := h X hX
    refine ⟨v, hvImpl, ?_⟩
    have hY : (FamilyOperations.comapSubmodule g hg (FamImpl.productSubmodules fun _ : Unit => (J (e (Sum.inr i))).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X =
        (J (e (Sum.inr i))).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y X := by
      show boxSum Finset.univ _ = _
      rw [Finset.univ_unique, ArithmeticProofFramework.ResidueGeometry.spanIdentity_8]
    rw [hY] at hd
    show dist v ((J (e (Sum.inr i))).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y X) ≤ 2 * sc.e
    simp at hd
    linarith

end boxInProof_38

end ArtinLSeries.MeanFixTheory
