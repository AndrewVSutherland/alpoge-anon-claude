module
public import P.DiophantineApplications.PolynomialValueRadicals.CastRingHomSeparableCondition

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

private lemma corollariesInProof_525 {F : Type} [Field F] [NumberField F] {f : ℚ[X]} {ε C C' : ℝ} (h : C ≤ C')
    (H : AevalNatDegreeCondition F f ε C) : AevalNatDegreeCondition F f ε C' :=
  fun x hx => (H x hx).trans (by linarith)

private lemma mulAddMulDivCancel {F : Type} [Field F] [NumberField F] {δ K : ℝ} (hδ : 0 < δ)
    (H : ∀ y : F, y ≠ 0 → y ≠ 1 → ht y ≤ (1 + δ) * logarithmicRadical y + K) : LogarithmicRadicalCondition_2 F δ (K / (1 + δ)) := by
  intro y hy0 hy1
  have h1 : (1 + δ) ≠ 0 := by positivity
  rw [mul_add, mul_div_cancel₀ K h1]
  exact H y hy0 hy1

private lemma logNonneg (F : Type) [Field F] [NumberField F] : 0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma addStrictBound_32 (m : ℕ) : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity

def corollariesInProof_48 (D C : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ → ℕ) (e H d n : ℕ) : ℕ := A d (D e H n) + C e H n

def corollariesInProof_76 (D C : ℕ → ℕ → ℕ → ℕ) (C' : ℕ → ℕ → ℕ) (e H d n : ℕ) : ℕ := C' d (D e H n) + C e H n

def corollariesInProof_167 (D C : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ) (e H n : ℕ) : ℕ := K (D e H n) + C e H n

theorem natDegreeLog_2 {D C : ℕ → ℕ → ℕ → ℕ} {A : ℕ → ℕ → ℕ} (hM : CastRingHomSeparableCondition_22 D C)
    (hA : ∀ d m : ℕ, RelativeInequalityAt d (1 / ((m : ℝ) + 1)) (A d m)) : CastRingHomSeparableCondition_4 (corollariesInProof_48 D C A) := by
  intro f hf H d n hH F _ _ hd
  set m := D f.natDegree H n
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hAddIdentity_8
  have hδ : 0 < δ := addStrictBound_32 m
  set L := log |(discr F : ℝ)|
  have hL : 0 ≤ L := logNonneg F
  have habc : LogarithmicRadicalCondition_2 F δ ((A d m : ℝ) * (1 + L) / (1 + δ)) := mulAddMulDivCancel hδ (hA d m F hd)
  refine corollariesInProof_525 ?_ (hM f hf H n hH F _ habc)
  have h1 : (A d m : ℝ) * (1 + L) / (1 + δ) ≤ (A d m : ℝ) * (1 + L) :=
    div_le_self (by positivity) (by linarith)
  have h2 : (C f.natDegree H n : ℝ) ≤ (C f.natDegree H n : ℝ) * (1 + L) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  simp only [corollariesInProof_48, Nat.cast_add]
  nlinarith

theorem natDegreeLog {D C : ℕ → ℕ → ℕ → ℕ} {C' : ℕ → ℕ → ℕ} (hM : CastRingHomSeparableCondition_22 D C)
    (hC : ∀ d m : ℕ, SharpInequalityAt d (1 / ((m : ℝ) + 1)) (C' d m)) : CastRingHomSeparableCondition_11 (corollariesInProof_76 D C C') := by
  intro f hf H d n hH F _ _ hd
  set m := D f.natDegree H n
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hAddIdentity_8
  have hδ : 0 < δ := addStrictBound_32 m
  set L := log |(discr F : ℝ)|
  have habc : LogarithmicRadicalCondition_2 F δ (L / d + (C' d m : ℝ) / (1 + δ)) := by
    intro y hy0 hy1
    have h1 : (1 + δ) ≠ 0 := by positivity
    have := hC d m F hd y hy0 hy1
    rw [← add_assoc, mul_add (1 + δ) _ ((C' d m : ℝ) / (1 + δ)), mul_div_cancel₀ _ h1]
    linarith
  refine corollariesInProof_525 ?_ (hM f hf H n hH F _ habc)
  have h1 : (C' d m : ℝ) / (1 + δ) ≤ (C' d m : ℝ) := div_le_self (by positivity) (by linarith)
  simp only [corollariesInProof_76, Nat.cast_add]
  linarith

theorem natDegreeDivLeSelf {D C : ℕ → ℕ → ℕ → ℕ} (F : Type) [Field F] [NumberField F] {K : ℕ → ℕ}
    (hM : CastRingHomSeparableCondition_22 D C) (hK : RelativeInequalityAtCondition_2 F K) : CastRingHomSeparableCondition_9 F (corollariesInProof_167 D C K) := by
  intro f hf H n hH
  set m := D f.natDegree H n
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hAddIdentity_8
  have hδ : 0 < δ := addStrictBound_32 m
  have habc : LogarithmicRadicalCondition_2 F δ ((K m : ℝ) / (1 + δ)) := mulAddMulDivCancel hδ (hK m)
  refine corollariesInProof_525 ?_ (hM f hf H n hH F _ habc)
  have h1 : (K m : ℝ) / (1 + δ) ≤ (K m : ℝ) := div_le_self (by positivity) (by linarith)
  simp only [corollariesInProof_167, Nat.cast_add]
  linarith

private lemma computableGt_136 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ) := by
  have h3 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have h2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  exact Computable.fst.pair (h2.pair h3)

theorem computableGt_87 {D C : ℕ → ℕ → ℕ → ℕ} {A : ℕ → ℕ → ℕ}
    (hD : Computable fun p : ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2)
    (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) (hA : Computable₂ A) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => corollariesInProof_48 D C A p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hD' : Computable fun p : ℕ × ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => D q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hD computableGt_136
  have hC'' : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => C q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hC computableGt_136
  have hA' : Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.2.2.1 (D p.1 p.2.1 p.2.2.2) :=
    hA.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)) hD'
  exact (Primrec.nat_add.to_comp).comp hA' hC''

theorem computableGt_74 {D C : ℕ → ℕ → ℕ → ℕ} {C' : ℕ → ℕ → ℕ}
    (hD : Computable fun p : ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2)
    (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) (hC' : Computable₂ C') :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => corollariesInProof_76 D C C' p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hD' : Computable fun p : ℕ × ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => D q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hD computableGt_136
  have hC'' : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => C q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hC computableGt_136
  have hS : Computable fun p : ℕ × ℕ × ℕ × ℕ => C' p.2.2.1 (D p.1 p.2.1 p.2.2.2) :=
    hC'.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)) hD'
  exact (Primrec.nat_add.to_comp).comp hS hC''

theorem computableGt_83 {D C : ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ}
    (hD : Computable fun p : ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2)
    (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => corollariesInProof_167 D C K p.1 p.2.1 p.2.2 := by
  exact (Primrec.nat_add.to_comp).comp (hK.comp hD) hC

end Corollaries
