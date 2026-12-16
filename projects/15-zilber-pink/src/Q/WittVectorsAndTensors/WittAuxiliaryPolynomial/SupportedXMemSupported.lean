module
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WittVectorIdentity
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.PderivCondition
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.RangeEqZero

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

namespace SumAntidiagonalSuccHbdTheory

theorem wittVectorIdentity_103 {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C) (g : A →+* B)
    (x : WittVector p A) : WittVector.map f (WittVector.map g x) = WittVector.map (f.comp g) x := by
  ext j; simp [WittVector.map_coeff]
theorem wittVectorEqX {A : Type*} [CommRing A] (f : A →+* A) (hf : ∀ x, f x = x) (x : WittVector p A) :
    WittVector.map f x = x := by
  ext j; simp [WittVector.map_coeff, hf]
theorem shiftEqP (i : Fin n) (P : MvPolynomial (V n) k) : (shift p k i P).coeff 0 = P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    show ((shift p k i) (algebraMap k _ c)).coeff 0 = algebraMap k _ c
    rw [AlgHom.commutes, Polynomial.algebraMap_apply, Polynomial.coeff_C_zero]
  | add P Q hP hQ => rw [map_add, Polynomial.coeff_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, Polynomial.mul_coeff_zero, hP]
    congr 1
    rw [show shift p k i (X v) = _ from depEqCoeff _ v]
    split_ifs
    · rw [Polynomial.coeff_zero_eq_eval_zero, GhostComponentTeichmullerGhostTheory.wittVectorEqCoeff_18]; simp [aevalIdentity]
    · simp [aevalIdentity, WittVector.map_coeff]
end SumAntidiagonalSuccHbdTheory

theorem constantCoeffIdentity_3 (z : Fin n → WittVector p k) (P : MvPolynomial (V n) k) :
    constantCoeff (trans z P) = ev k z P := by
  have hu : ∀ i, WittVector.map (constantCoeff : MvPolynomial (V n) k →+* k)
      (aevalIdentity p k i) = 0 := by
    intro i; ext j; simp [aevalIdentity, WittVector.map_coeff]
  have hc : ∀ i, WittVector.map (constantCoeff : MvPolynomial (V n) k →+* k)
      (coeffEqSupport p k (MvPolynomial (V n) k) (z i)) = z i := by
    intro i
    rw [WittVectorDegrees.coeffEqSupport, SumAntidiagonalSuccHbdTheory.wittVectorIdentity_103]
    exact SumAntidiagonalSuccHbdTheory.wittVectorEqX _ (fun x => by simp) _
  have key : (constantCoeff : MvPolynomial (V n) k →+* k).comp
      (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k) =
      (ev k z : MvPolynomial (V n) k →+* k) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show constantCoeff (trans z (C c)) = ev k z (C c)
      simp [MvPolynomial.algHom_C]
    · intro v
      show constantCoeff (trans z (X v)) = ev k z (X v)
      simp only [WittVectorDegrees.trans, depEqCoeff]
      rw [← WittVector.map_coeff (constantCoeff : MvPolynomial (V n) k →+* k), map_add, hu, hc,
        add_zero]
  exact DFunLike.congr_fun key P
theorem shiftGt_4 (z : Fin n → WittVector p k) : TopComapBoundConstData (fun i => shift p k i) (trans z) := by
  intro i P a
  show trans z ((shift p k i P).coeff a) = (shift p k i (trans z P)).coeff a
  have hptImpl : ∀ i', WittVector.map
      ((Polynomial.mapAlgHom (trans z) :
          (MvPolynomial (V n) k)[X] →ₐ[k] (MvPolynomial (V n) k)[X]) :
        (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X])
      (WittVector.map Polynomial.C (aevalIdentity p k i') +
        if i' = i then WittVector.teichmuller p Polynomial.X else 0) =
      WittVector.map (shift p k i : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X])
        (coeffEqSupport p k _ (z i') + aevalIdentity p k i') := by
    intro i'
    have h1 : ((Polynomial.mapAlgHom (trans z) : (MvPolynomial (V n) k)[X] →ₐ[k]
        (MvPolynomial (V n) k)[X]) : (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X]).comp
        Polynomial.C =
        Polynomial.C.comp (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k) :=
      RingHom.ext fun x => by simp [Polynomial.coe_mapAlgHom]
    have h2 : (Polynomial.C : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X]).comp
        (algebraMap k (MvPolynomial (V n) k)) = algebraMap k (MvPolynomial (V n) k)[X] :=
      RingHom.ext fun c => (Polynomial.algebraMap_apply c).symm
    have hT : WittVector.map (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k)
        (aevalIdentity p k i') = coeffEqSupport p k _ (z i') + aevalIdentity p k i' := wittVectorEqAevalIdentity_2 _ i'
    have hS : WittVector.map (shift p k i : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X])
        (aevalIdentity p k i') = WittVector.map Polynomial.C (aevalIdentity p k i') +
          (if i' = i then WittVector.teichmuller p Polynomial.X else 0) := wittVectorEqAevalIdentity_2 _ i'
    have hd : WittVector.map ((Polynomial.mapAlgHom (trans z) : (MvPolynomial (V n) k)[X] →ₐ[k]
        (MvPolynomial (V n) k)[X]) : (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X])
        (if i' = i then WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
          else 0) =
        if i' = i then WittVector.teichmuller p Polynomial.X else 0 := by
      split_ifs
      · rw [WittVector.map_teichmuller]; simp [Polynomial.coe_mapAlgHom]
      · exact map_zero _
    rw [map_add, map_add, wittVectorIdentity_40, hS, hd, SumAntidiagonalSuccHbdTheory.wittVectorIdentity_103, h1, ← SumAntidiagonalSuccHbdTheory.wittVectorIdentity_103, hT, map_add,
      WittVectorDegrees.coeffEqSupport, WittVectorDegrees.coeffEqSupport, SumAntidiagonalSuccHbdTheory.wittVectorIdentity_103, h2, add_assoc]
  have key : Polynomial.mapAlgHom (trans z) (shift p k i P) = shift p k i (trans z P) := by
    unfold WittVectorDegrees.shift WittVectorDegrees.trans
    rw [subfieldIdentity, subfieldIdentity]
    exact congrArg (fun Z => ev k Z P) (funext hptImpl)
  rw [← key, Polynomial.coe_mapAlgHom, Polynomial.coeff_map]
  rfl
theorem supportedToSubring (z : Fin n → WittVector p k) : ConstVarSaturationData wittVector_52 (trans z) := by
  rintro ⟨i, j⟩
  have hc : ∀ l, (coeffEqSupport p k (MvPolynomial (V n) k) (z i)).coeff l ∈
      supported k {u : V n | wittVector_52 u < wittVector_52 (i, j)} := by
    intro l; rw [WittVectorDegrees.coeffEqSupport, WittVector.map_coeff]; exact Subalgebra.algebraMap_mem _ _
  have hu : ∀ l < j, (aevalIdentity p k i).coeff l ∈ supported k {u : V n | wittVector_52 u < wittVector_52 (i, j)} := by
    intro l hl
    simp only [aevalIdentity, WittVector.coeff_mk]
    apply X_mem_supported.2
    show wittVector_52 (i, l) < wittVector_52 (i, j)
    have := i.pos
    simp only [wittVector_52]; nlinarith
  have key := coeffMemA (supported k {u : V n | wittVector_52 u < wittVector_52 (i, j)}).toSubring j
    (fun l _ => hc l) hu
  have h := add_mem key (hc j)
  rw [sub_right_comm, sub_add_cancel] at h
  simpa [WittVectorDegrees.trans, depEqCoeff, aevalIdentity] using h
namespace SumAntidiagonalSuccHbdTheory

theorem shiftEqWittVector (i : Fin n) (v : V n) : shift p k i (X v) =
    (WittVector.map Polynomial.C (aevalIdentity p k v.1) +
      if v.1 = i then WittVector.teichmuller p Polynomial.X else 0).coeff v.2 := by
  exact depEqCoeff _ v
theorem wittVectorEqPolynomial (i : Fin n) (j : ℕ) :
    (WittVector.map Polynomial.C (aevalIdentity p k i)).coeff j = Polynomial.C (X (i, j)) := by
  simp [aevalIdentity, WittVector.map_coeff]
theorem wittVectorMemSupported (s : Set (V n)) (l a : ℕ) :
    ((WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l).coeff a ∈
      supported k s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [WittVector.teichmuller_coeff_zero, Polynomial.coeff_X]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hl]; simp
private theorem polynomialIffCoeff {s : Set (V n)} {f : (MvPolynomial (V n) k)[X]} :
    f ∈ (Polynomial.mapRingHom (supported k s).toSubring.subtype).range ↔
      ∀ a, f.coeff a ∈ supported k s := by
  constructor
  · rintro ⟨g, rfl⟩ a
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    exact (g.coeff a).2
  · intro h
    obtain ⟨g, hg⟩ := (Polynomial.lifts_iff_coeff_lifts (f := (supported k s).toSubring.subtype)
      f).2 fun a => ⟨⟨_, h a⟩, rfl⟩
    exact ⟨g, hg⟩
theorem valueEqZero_7 (i : Fin n) (v : V n) (a : ℕ) :
    (shift p k i (X v)).coeff a ∈ supported k {u | wittVector_52 u ≤ wittVector_52 v} := by
  have hx : ∀ l ≤ v.2, (WittVector.map Polynomial.C (aevalIdentity p k v.1)).coeff l ∈
      (Polynomial.mapRingHom (supported k {u : V n | wittVector_52 u ≤ wittVector_52 v}).toSubring.subtype).range := by
    intro l hl
    rw [polynomialIffCoeff, wittVectorEqPolynomial]
    intro b
    rw [Polynomial.coeff_C]
    split_ifs
    · apply X_mem_supported.2
      show wittVector_52 (v.1, l) ≤ wittVector_52 v
      simp only [wittVector_52]; gcongr
    · exact zero_mem _
  have hy : ∀ l, (if v.1 = i then
      WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X]) else 0).coeff l ∈
      (Polynomial.mapRingHom (supported k {u : V n | wittVector_52 u ≤ wittVector_52 v}).toSubring.subtype).range := by
    intro l; rw [polynomialIffCoeff]; intro b
    split_ifs
    · exact wittVectorMemSupported _ l b
    · simp
  have h := add_mem (coeffMemA _ v.2 (fun l hl => hx l hl.le) (fun l _ => hy l))
    (add_mem (hx v.2 le_rfl) (hy v.2))
  rw [sub_sub, sub_add_cancel] at h
  rw [shiftEqWittVector]
  exact polynomialIffCoeff.1 h a
end SumAntidiagonalSuccHbdTheory

namespace SumAntidiagonalSuccHbdTheory

def mvPolynomialInProof_451 (σ : Type*) (w : σ → ℕ) : MulCompatibleAddSubgroups (MvPolynomial σ k)[X] where
  F x := { carrier := {G | ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x}
           zero_mem' := fun a c hc => by simp at hc
           add_mem' := fun {G H} hG hH a c hc => by
             classical
             rw [Polynomial.coeff_add] at hc
             rcases Finset.mem_union.mp (support_add hc) with h | h
             exacts [hG a c h, hH a c h]
           neg_mem' := fun {G} hG a c hc => hG a c (by simpa using hc) }
  one := by
    intro a c hc
    rw [Polynomial.coeff_one] at hc
    split_ifs at hc with h
    · subst h; rw [← C_1] at hc; rw [WeightedHomogeneousComponentEqZeroTheory.aEqZero_4 hc]; simp
    · simp at hc
  mul := by
    intro x y G H hG hH a c hc
    classical
    rw [Polynomial.coeff_mul] at hc
    obtain ⟨⟨b, d⟩, hbdImpl, hc'⟩ := Finset.mem_biUnion.mp (support_sum hc)
    obtain ⟨c1, h1, c2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hc')
    have hbd' : b + d = a := by simpa using hbdImpl
    have e1 := hG b c1 h1
    have e2 := hH d c2 h2
    rw [← e1, ← e2, map_add, ← hbd']; push_cast; ring

theorem mvPolynomialIffCoeff_2 {σ : Type*} {w : σ → ℕ} {x : ℤ} {G : (MvPolynomial σ k)[X]} :
    G ∈ (mvPolynomialInProof_451 σ w).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x :=
  Iff.rfl
theorem hom (i : Fin n) (v : V n) (a : ℕ) :
    ∀ c ∈ ((shift p k i (X v)).coeff a).support, Finsupp.weight (depInProof_15 p) c + a = depInProof_15 p v := by
  intro c hc
  have hW : AnalyticAtCondition (mvPolynomialInProof_451 (k := k) (V n) (depInProof_15 p)) 1 v.2
      (WittVector.map Polynomial.C (aevalIdentity p k v.1) +
        if v.1 = i then WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
        else 0) := by
    refine AnalyticAtCondition.add ?_ ?_
    · intro j _
      rw [wittVectorEqPolynomial, mvPolynomialIffCoeff_2]
      intro b c' hc'
      rw [Polynomial.coeff_C] at hc'
      split_ifs at hc' with hb
      · rw [WeightedHomogeneousComponentEqZeroTheory.aEqFinsupp hc', WeightedHomogeneousComponentEqZeroTheory.finsuppIdentity_10, hb]; simp [depInProof_15]
      · simp at hc'
    · split_ifs
      · refine AnalyticAtCondition.lamWittVector ?_
        rw [mvPolynomialIffCoeff_2]; intro b c' hc'
        rw [Polynomial.coeff_X] at hc'
        split_ifs at hc' with hb
        · rw [← C_1] at hc'; rw [WeightedHomogeneousComponentEqZeroTheory.aEqZero_4 hc', ← hb]; simp
        · simp at hc'
      · exact AnalyticAtCondition.aevalIff
  have h := mvPolynomialIffCoeff_2.1 (hW v.2 le_rfl) a c (by rw [shiftEqWittVector] at hc; exact hc)
  have h' : ((Finsupp.weight (depInProof_15 p) c + a : ℕ) : ℤ) = ((depInProof_15 p v : ℕ) : ℤ) := by
    rw [h]; simp [depInProof_15]
  exact_mod_cast h'
def aevalEqPolynomial (i : Fin n) : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k) where
  toFun P := (shift p k i P).coeff 1
  map_add' P Q := by simp
  map_smul' c P := by simp
  map_one_eq_zero' := by simp [Polynomial.coeff_one]
  leibniz' P Q := by
    show (shift p k i (P * Q)).coeff 1 = P • (shift p k i Q).coeff 1 + Q • (shift p k i P).coeff 1
    rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [shiftEqP, smul_eq_mul]
    ring

theorem shiftCoeff (i : Fin n) (P : MvPolynomial (V n) k) :
    aevalEqPolynomial (p := p) i P = (shift p k i P).coeff 1 := rfl
end SumAntidiagonalSuccHbdTheory

theorem depInProof_37 [CharP k p] [PerfectRing k p] :
    LocSubmoduleCondition_2 (depInProof_15 p) (wittVector_52 (n := n)) (fun i => shift p k i) := by
  refine ⟨fun v => pow_pos (Fact.out : Nat.Prime p).pos _, ?_,
    SumAntidiagonalSuccHbdTheory.shiftEqP,
    SumAntidiagonalSuccHbdTheory.hom, SumAntidiagonalSuccHbdTheory.valueEqZero_7, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [wittVector_52] at h
    have ha := a.isLt
    have hc := c.isLt
    have hbdImpl : b = d := by
      rcases lt_trichotomy b d with hbdImpl | hbdImpl | hbdImpl
      · exfalso; have : (b + 1) * n ≤ d * n := Nat.mul_le_mul_right _ hbdImpl; nlinarith
      · exact hbdImpl
      · exfalso; have : (d + 1) * n ≤ b * n := Nat.mul_le_mul_right _ hbdImpl; nlinarith
    subst hbdImpl
    exact Prod.ext (Fin.ext (Nat.add_left_cancel h)) rfl
  · intro F hF
    by_contra hallImpl
    push_neg at hallImpl
    refine notIrreducible (p := p) (fun v => ?_) hF
    refine pderivEqZero_7 v.1 (SumAntidiagonalSuccHbdTheory.aevalEqPolynomial (p := p) v.1) ?_ ?_ ?_
      (by rw [SumAntidiagonalSuccHbdTheory.shiftCoeff]; exact hallImpl v.1) v.2
    · intro u hu
      simp [SumAntidiagonalSuccHbdTheory.shiftCoeff, SumAntidiagonalSuccHbdTheory.shiftEqWittVector, hu, SumAntidiagonalSuccHbdTheory.wittVectorEqPolynomial]
    · simp [SumAntidiagonalSuccHbdTheory.shiftCoeff, SumAntidiagonalSuccHbdTheory.shiftEqWittVector, SumAntidiagonalSuccHbdTheory.wittVectorEqPolynomial,
        WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero]
    · intro j hj
      have := rangeEqZero_2 (p := p) (aevalIdentity p k v.1) j hj
      simpa [SumAntidiagonalSuccHbdTheory.shiftCoeff, SumAntidiagonalSuccHbdTheory.shiftEqWittVector, aevalIdentity] using this
end WittVectorDegrees
