module

public import P.DiophantineApplications.PowerSeriesAtPoints.Hermite

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace NatDegreeAddEqRightOfNatDegreeLtTheory

open Polynomial MulEqLinearIndependentSmulTheory CommutesPowerSeriesTheory DerivMulNotMemTheory LeSubOfAddLeDZeroTheory NatDegreeProdOfMonicGeomSumTheory Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} (Y : EtaleCoordinatesCoordConstPrimesData P)

theorem sumIdentity_53 {α : Type} (s : Finset α) (G : α → Fin (𝓑.m + 1) → P.L[X]) :
    gramEqDet 𝓑 Y.y (fun l => ∑ p ∈ s, G p l) = ∑ p ∈ s, gramEqDet 𝓑 Y.y (G p) := by
  simp only [gramEqDet, map_sum, sum_mul]
  exact sum_comm

theorem aevalIffNeZero (p : 𝓑.CardCarrier ⊕ ι) : Y.aevalIff_4 p ≠ 0 := by
  rw [aevalIffEqAeval]; exact mvPolynomialNeZero Y (X_sub_C_ne_zero _)

def mvPolynomialInProof_133 (p : 𝓑.CardCarrier ⊕ ι) : P.L := P.x p 𝓑.t

def expBound (r : 𝓑.CardCarrier ⊕ ι →₀ P.L) (l : Fin (𝓑.m + 1)) (p : 𝓑.CardCarrier ⊕ ι) : P.L := r p * P.x p (𝓑.dual l)

theorem aevalSupport (r : 𝓑.CardCarrier ⊕ ι →₀ P.L) :
    aeval (Y.y 𝓑.t) (monicXSubC r.support (mvPolynomialInProof_133 (P := P))) * (r.sum fun p c => c • Y.kernel p) =
      gramEqDet 𝓑 Y.y (fun l => eraseInProof_10 r.support (mvPolynomialInProof_133 (P := P)) (expBound r l)) := by
  simp only [eraseInProof_10, sumIdentity_53, Finsupp.sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have e1 : (fun l => C (expBound r l p) * eraseInProof_13 r.support (mvPolynomialInProof_133 (P := P)) p) =
      fun l => eraseInProof_13 r.support (mvPolynomialInProof_133 (P := P)) p * (C (r p) * C (P.x p (𝓑.dual l))) := by
    funext l; rw [expBound, map_mul]; ring
  rw [e1, mulEqAeval_2, mulEqAlgebraMap_3, ← eraseIdentity_5 _ _ hp, map_mul, kernelEqSub, mvPolynomialInProof_133, ← aevalIffEqAeval]
  change _ = _ * (_ * elimOnePoint Y p)
  rw [Algebra.smul_def]
  field_simp [aevalIffNeZero Y p]

theorem sumEqSupport_2 (r : 𝓑.CardCarrier ⊕ ι →₀ P.L) (l : Fin (𝓑.m + 1)) (j : Fin (𝓑.d l - 1)) :
    (r.sum fun p c => c • inlIdentity P p) ⟨l, j⟩ = hermiteInProof_4 r.support (mvPolynomialInProof_133 (P := P)) (expBound r l) j := by
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hermiteInProof_4, expBound, mvPolynomialInProof_133, inlIdentity, MatrixIsSymmHermiteHermiteData.s,
    map_mul, map_pow]
  exact sum_congr rfl fun p _ => by ring

theorem iffSumInlIdentity (r : 𝓑.CardCarrier ⊕ ι →₀ P.L) : (r.sum fun p c => c • inlIdentity P p) = 0 ↔
    ∀ l j, j + 1 < 𝓑.d l → hermiteInProof_4 r.support (mvPolynomialInProof_133 (P := P)) (expBound r l) j = 0 := by
  constructor
  · intro h l j hj
    have := congrFun h ⟨l, ⟨j, by omega⟩⟩
    rwa [sumEqSupport_2] at this
  · intro h
    funext ⟨l, j⟩
    rw [sumEqSupport_2]
    exact h l j (by have := j.2; omega)

theorem supportMvPolynomial_2 (r : 𝓑.CardCarrier ⊕ ι →₀ P.L) : monicXSubC r.support (mvPolynomialInProof_133 (P := P)) ≠ 0 :=
  (monicInProof_18 _ _).ne_zero

theorem sumIff_3 (r : 𝓑.CardCarrier ⊕ ι →₀ P.L) :
    (r.sum fun p c => c • Y.kernel p) ∈ subalgebraInProof_93 Y ↔ (r.sum fun p c => c • inlIdentity P p) = 0 := by
  rw [iffSumInlIdentity]
  set PullBindCondition := monicXSubC r.support (mvPolynomialInProof_133 (P := P))
  have hdegImpl : PullBindCondition.natDegree = r.support.card := natDegreeEqCard_3 _ _
  constructor
  · rintro ⟨Q, hQ, c, hc, hAddLeS⟩ l j hj
    refine valueEqZero_720 _ _ _ _ ?_ j hj
    have e : gramEqDet 𝓑 Y.y (fun l => PullBindCondition * c l) =
        gramEqDet 𝓑 Y.y (fun l => Q * eraseInProof_10 r.support (mvPolynomialInProof_133 (P := P)) (expBound r l)) := by
      rw [mulEqAeval_2, mulEqAeval_2, ← aevalSupport, ← hAddLeS]; ring
    have hl := congrFun (injectiveInProof_82 Y e) l
    have hf := (hc l).pivotInProof PullBindCondition
    rw [hl] at hf
    exact SignIdentityWittVectorCondition.eqOrNeMvPolynomial hQ (hf.mono le_rfl (by omega))
  · intro h
    refine ⟨PullBindCondition, supportMvPolynomial_2 r, _, fun l => ?_, aevalSupport Y r⟩
    rw [hdegImpl]
    exact eraseCard_2 _ _ _ _ (h l)

theorem algebraMapEqH (r : 𝓑.CardCarrier ⊕ ι →₀ P.L) {h : Y.E} (hB : h ∈ subalgebraInProof_17 Y)
    (hinf : (r.sum fun p c => c • Y.kernel p) + h ∈ subalgebraInProof_93 Y) : ∃ c, algebraMap P.L Y.E c = h := by
  obtain ⟨b, rfl⟩ := hB
  obtain ⟨Q, hQ, c, hc, hAddLeS⟩ := hinf
  set PullBindCondition := monicXSubC r.support (mvPolynomialInProof_133 (P := P))
  set F := fun l => eraseInProof_10 r.support (mvPolynomialInProof_133 (P := P)) (expBound r l)
  have hdegImpl : PullBindCondition.natDegree = r.support.card := natDegreeEqCard_3 _ _
  have e : gramEqDet 𝓑 Y.y (fun l => PullBindCondition * c l) = gramEqDet 𝓑 Y.y (fun l => Q * (F l + PullBindCondition * b l)) := by
    have e2 : (fun l => Q * (F l + PullBindCondition * b l)) = (fun l => Q * F l) + fun l => Q * (PullBindCondition * b l) := by
      funext l; simp [mul_add]
    rw [e2, addIdentity_7, mulEqAeval_2, mulEqAeval_2, mulEqAeval_2, mulEqAeval_2, ← aevalSupport,
      ← hAddLeS, show monicXSubC r.support (mvPolynomialInProof_133 (P := P)) = PullBindCondition from rfl]
    ring
  have elimSym_2 : ∀ l, SignIdentityWittVectorCondition (F l + PullBindCondition * b l) (𝓑.d l) r.support.card := by
    intro l
    have hl := congrFun (injectiveInProof_82 Y e) l
    have hf := (hc l).pivotInProof PullBindCondition
    rw [hl] at hf
    exact SignIdentityWittVectorCondition.eqOrNeMvPolynomial hQ (hf.mono le_rfl (by omega))
  have hb : ∀ l, b l ≠ 0 → 𝓑.d l = 0 ∧ (b l).natDegree = 0 := by
    intro l hbl
    have hPb : (PullBindCondition * b l).natDegree = r.support.card + (b l).natDegree := by
      rw [natDegree_mul (supportMvPolynomial_2 r) hbl, hdegImpl]
    have hsum : (F l + PullBindCondition * b l).natDegree = r.support.card + (b l).natDegree ∧ F l + PullBindCondition * b l ≠ 0 := by
      rcases eraseCard r.support (mvPolynomialInProof_133 (P := P)) (expBound r l) with h0 | h0
      · change F l = 0 at h0
        rw [h0, zero_add]
        exact ⟨hPb, mul_ne_zero (supportMvPolynomial_2 r) hbl⟩
      · have hlt : (F l).natDegree < (PullBindCondition * b l).natDegree := by rw [hPb]; change (F l).natDegree + 1 ≤ _ at h0; omega
        refine ⟨by rw [natDegree_add_eq_right_of_natDegree_lt hlt,    hPb], fun h1 => ?_⟩
        have := natDegree_add_eq_right_of_natDegree_lt hlt
        rw [h1, natDegree_zero, hPb] at this
        have hpos : 0 < (F l).natDegree + 1 := by omega
        omega
    rcases elimSym_2 l with h1 | h1
    · exact absurd h1 hsum.2
    · rw [hsum.1] at h1; omega
  have hb0Impl : ∀ l, l ≠ 0 → b l = 0 := fun l hl => by
    by_contra h'
    exact (𝓑.d_pos l hl).ne' (hb l h').1
  refine ⟨(b 0).coeff 0, (algebraMapIdentity_97 𝓑 Y.y _).symm.trans ?_⟩
  congr 1
  funext l
  by_cases hl : l = 0
  · subst hl
    rw [if_pos rfl]
    rcases eq_or_ne (b 0) 0 with h0 | h0
    · rw [h0]; simp
    · exact (eq_C_of_natDegree_eq_zero (hb 0 h0).2).symm
  · rw [if_neg hl, hb0Impl l hl]

end NatDegreeAddEqRightOfNatDegreeLtTheory
end Corollaries.Curves
