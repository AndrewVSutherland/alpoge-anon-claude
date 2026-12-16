module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.Triv

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory.subringInProof_5
open Flat (Vleft)
variable {H : PostCarrier_2} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K''] (F : Flat)
  {h s G R : ℝ}

def addBound_20 (R G : ℝ) : ℝ := Real.exp (Real.pi * R * Real.log 2 / G)

theorem addBoundPos_2 (R G : ℝ) : 0 < addBound_20 R G := Real.exp_pos _

theorem expLeAddBound {Q : Type} [Fintype Q] (q : Q → EuclideanPlane) (hG : 0 < G) (hh : 0 ≤ h)
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R ∨ q p = !₂[0, h]) :
    Real.exp ((Vleft (Sum.elim (fun v : aevalMembership H.L => H.surjectiveIffValuation h s v) q) -
      Vleft fun v : aevalMembership H.L => H.surjectiveIffValuation h s v) * Real.log (Fintype.card Bool) / G) ≤
      addBound_20 R G := by
  have hV := vleftLeAdd (Sum.elim (fun v : aevalMembership H.L => H.surjectiveIffValuation h s v) q) hh hR (by
    rintro (⟨v, hvImpl⟩ | p)
    · simp only [aevalMembership, mem_insert, mem_singleton] at hvImpl
      rcases hvImpl with rfl | rfl
      · exact .inl (by simpa [PostCarrier_2.surjectiveIffValuation] using hR)
      · exact .inr ⟨h, ⟨hh, le_rfl⟩, rfl⟩
    · exact (hq p).imp id fun e => ⟨h, ⟨hh, le_rfl⟩, e⟩)
  have := H.hLeVleft hh s
  rw [addBound_20, Fintype.card_bool, Nat.cast_ofNat]
  gcongr
  linarith

def recZModLab (P : subringInProof_5 H K') (Z : subringInProof_5 H K) (h s : ℝ) : kroneckerMapTraceEnd :=
  ((cutOutInWeightGt H K ⊞ Z).recZMod h s).recInProof_3 .o fun x => (cardEqAlgebraMap P h (lab (cutOutInWeightGt H K) Z h s .o x)).zMod_7 F

theorem nodeNeZero_2 {P : subringInProof_5 H K'} (hP : (P.recZMod h h).T ≠ 0) : ∀ m, (cardEqAlgebraMap P h m).T ≠ 0
  | false => trivNeZero
  | true => hP

private theorem valueNonneg_420 (a : kroneckerMapTraceEnd) : 0 ≤ kroneckerMapTraceEnd.ex F G a := by
  unfold kroneckerMapTraceEnd.ex; split_ifs <;> positivity

theorem symDistinctLeAddBound {P : subringInProof_5 H K'} (hP : (P.recZMod h h).T ≠ 0) (Z : subringInProof_5 H K) (hG : 0 < G)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    (P.symDistinct K ⊞ Z).ex F h s G ≤ (recZModLab F P Z h s).ex F G * addBound_20 R G := by
  have h1 : ((P.symDistinct K ⊞ Z).recZMod h s).ZXCondition (symDistinctRecZMod P Z h s) := kroneckerMapTraceEnd.evalDistinct_6 _ _ _ _
  refine ((h1.trans (zXConditionComapIdentity P Z h s).1).sumLeCard F hG).trans ?_
  refine (kroneckerMapTraceEnd.zModBound_8 F _ _ _ (recZModAevalMembership (cutOutInWeightGt H K) Z h s) (v₀ := .o) (by simp [aevalMembership])
    (cardEqAlgebraMap P h) (nodeNeZero_2 hP) hG).trans (mul_le_mul_of_nonneg_left ?_ (valueNonneg_420 F _))
  refine expLeAddBound _ hG hh hR ?_
  rintro ⟨_ | _, v⟩
  · exact Empty.elim v
  · cases v with
    | o => exact .inl (by simpa [cardEqAlgebraMap, PostCarrier_2.surjectiveIffValuation] using hR)
    | hidImpl l => exact .inl (hd l)
    | _ => exact .inr rfl

theorem symDistinctBound {P : subringInProof_5 H K'} (hP : (P.recZMod h h).T ≠ 0) (Z : subringInProof_5 H K) (hG : 0 < G)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    (recZModLab F P Z h s).ex F G ≤ (P.symDistinct K ⊞ Z).ex F h s G * addBound_20 R G := by
  refine (kroneckerMapTraceEnd.zModBound_16 F ((cutOutInWeightGt H K ⊞ Z).recZMod h s) .o (lab (cutOutInWeightGt H K) Z h s .o) (cardEqAlgebraMap P h)
    (nodeNeZero_2 hP) hG).trans (((zXConditionComapIdentity P Z h s).2.sumLeCard F hG).trans ?_)
  exact (kroneckerMapTraceEnd.expBound_16 F _ _ _ (recZModAevalMembership (P.symDistinct K) Z h s) (v₀ := .o) (by simp [aevalMembership]) H.d
    hG).trans (mul_le_mul_of_nonneg_left (expLeAddBound _ hG hh hR fun l => .inl (hd l))
      (valueNonneg_420 F _))

theorem zXCondition_14 {P : subringInProof_5 H K'} {P' : subringInProof_5 H K''} (hvImpl : (P.recZMod h h).zMod_7 F ≤ (P'.recZMod h h).zMod_7 F)
    (Z : subringInProof_5 H K) : (recZModLab F P Z h s).ZXCondition (recZModLab F P' Z h s) := by
  refine keyProdIteZero id (fun _ _ _ e => e _ rfl) (fun _ => rfl) fun x _ => ?_
  have key : ∀ b, (cardEqAlgebraMap P h b).zMod_7 F ≤ (cardEqAlgebraMap P' h b).zMod_7 F
    | false => le_rfl
    | true => hvImpl
  simp only [recZModLab, kroneckerMapTraceEnd.supportLeUniv, kroneckerMapTraceEnd.recInProof_3, kroneckerMapTraceEnd.leftInvSourceEq, id]
  refine add_le_add (sum_le_sum fun v _ => add_le_add le_rfl ?_) le_rfl
  split_ifs
  exacts [key _, le_rfl]

theorem addBoundSymDistinct {P : subringInProof_5 H K'} {P' : subringInProof_5 H K''} (hP : (P.recZMod h h).T ≠ 0)
    (hvImpl : P.ex F h h h ≤ P'.ex F h h h) (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : Le F h s G (addBound_20 R G ^ 2) (P.symDistinct K) (P'.symDistinct K) := by
  have hP' : (P'.recZMod h h).T ≠ 0 := fun e =>
    lt_irrefl 0 (((kroneckerMapTraceEnd.valuePos_29 F h hP).trans_le hvImpl).trans_eq (ite_eq_left e : kroneckerMapTraceEnd.ex F h _ = 0))
  have hrv : (P.recZMod h h).zMod_7 F ≤ (P'.recZMod h h).zMod_7 F := by
    rw [subringInProof_5.ex, subringInProof_5.ex] at hvImpl
    simpa [kroneckerMapTraceEnd.ex, hP, hP', div_le_div_iff_of_pos_right hh] using hvImpl
  intro Z
  calc _ ≤ _ := symDistinctLeAddBound F hP Z hG hh.le hR hd
    _ ≤ _ := mul_le_mul_of_nonneg_right (((zXCondition_14 F hrv Z).sumLeCard F hG).trans
      (symDistinctBound F hP' Z hG hh.le hR hd)) (addBoundPos_2 R G).le
    _ = _ := by ring

end ArithmeticProofFramework.FlatRealization.BlankFlatTheory.subringInProof_5
