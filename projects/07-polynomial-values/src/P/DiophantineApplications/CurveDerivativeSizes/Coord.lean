module
public import P.DiophantineApplications.PowerSeriesAtPoints.ResidualByPow

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Module IntermediateField Finset Polynomial

namespace MatrixInProof_4

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} (Y : EtaleCoordinatesCoordConstPrimesData P)

theorem injectiveAeval_3 : Function.Injective (aeval (R := k) (AdjoinSimple.gen k 𝓑.t)) := by
  intro p q hpq
  apply transcendental_iff_injective.mp 𝓑.transcendental
  have := congrArg (k⟮𝓑.t⟯).val hpq
  simpa [← aeval_algHom_apply] using this

theorem linearIndependentGtAdjoinSimple_3 (N : ℕ) :
    LinearIndependent k fun n : Fin N => (AdjoinSimple.gen k 𝓑.t) ^ (n : ℕ) := by
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (aeval (AdjoinSimple.gen k 𝓑.t)).toLinearMap (LinearMap.ker_eq_bot.mpr injectiveAeval_3)
  have h' := h.comp (fun n : Fin N => (n : ℕ)) Fin.val_injective
  convert h' using 1
  ext n
  simp

theorem linearIndependentGtPow_13 (N : ℕ) :
    LinearIndependent k fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2 := by
  have h := linearIndependent_smul (linearIndependentGtAdjoinSimple_3 (𝓑 := 𝓑) N) 𝓑.ω.linearIndependent
  convert h using 1
  ext q
  simp [Algebra.smul_def]

def coordImpl : Y.E := Y.y 𝓑.t

theorem valueEqZero_56 (a : Fin (𝓑.m + 1) → P.L[X])
    (h : ∑ l, aeval (coordImpl Y) (a l) * Y.y (𝓑.ω l) = 0) (l : Fin (𝓑.m + 1)) : a l = 0 := by
  set N := (univ.sup fun l => (a l).natDegree) + 1
  have hN : ∀ l, (a l).natDegree < N := fun l =>
    Nat.lt_succ_of_le (le_sup (f := fun l => (a l).natDegree) (mem_univ l))
  let v : Fin N × Fin (𝓑.m + 1) → K := fun q => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2
  have hvImpl : LinearIndependent P.L (Y.y ∘ v) := by
    have h1 := Y.independent _ (v ∘ finProdFinEquiv.symm)
      ((linearIndependentGtPow_13 N).comp _ finProdFinEquiv.symm.injective)
    have h2 := h1.comp _ finProdFinEquiv.injective
    convert h2 using 1
    ext q
    simp
  have hsum : ∑ q, (a q.2).coeff q.1 • (Y.y ∘ v) q = 0 := by
    rw [← h, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun l _ => ?_
    rw [aeval_eq_sum_range' (hN l), sum_mul,
      ← Fin.sum_univ_eq_sum_range (fun n => (a l).coeff n • coordImpl Y ^ n * Y.y (𝓑.ω l)) N]
    refine sum_congr rfl fun n _ => ?_
    simp [v, coordImpl]
  ext n
  by_cases hn : n < N
  · simpa using Fintype.linearIndependent_iff.mp hvImpl _ hsum (⟨n, hn⟩, l)
  · simp [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hN l) (not_lt.mp hn))]

def LamMatrixDetCondition (f : Y.E) : Prop :=
  ∃ a : Fin (𝓑.m + 1) → P.L[X], f = ∑ l, aeval (coordImpl Y) (a l) * Y.y (𝓑.ω l)

variable {Y}

theorem LamMatrixDetCondition.add {f g : Y.E} (hf : LamMatrixDetCondition Y f) (hg : LamMatrixDetCondition Y g) :
    LamMatrixDetCondition Y (f + g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨a + b, by simp [add_mul, sum_add_distrib]⟩

theorem LamMatrixDetCondition.aevalCoord_2 {f : Y.E} (hf : LamMatrixDetCondition Y f) (h : P.L[X]) :
    LamMatrixDetCondition Y (aeval (coordImpl Y) h * f) := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨fun l => h * a l, by simp [mul_sum, mul_assoc]⟩

theorem LamMatrixDetCondition.mprInProof {α : Type} (s : Finset α) {f : α → Y.E} (hf : ∀ i ∈ s, LamMatrixDetCondition Y (f i)) :
    LamMatrixDetCondition Y (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => LamMatrixDetCondition.add) ⟨0, by simp⟩ hf

theorem oneIdentity_398 : Y.y (𝓑.ω 0) = 1 := by
  rw [𝓑.hOneIdentity_2]
  simp

theorem aevalCoord_3 (h : P.L[X]) : LamMatrixDetCondition Y (aeval (coordImpl Y) h) :=
  ⟨Pi.single 0 h, by simp [Pi.single_apply, apply_ite (aeval (coordImpl Y)), ite_mul, oneIdentity_398]⟩

theorem singleSingleApply_2 (l : Fin (𝓑.m + 1)) : LamMatrixDetCondition Y (Y.y (𝓑.ω l)) :=
  ⟨Pi.single l 1, by simp [Pi.single_apply]⟩

theorem aevalIdentity_505 (q : k[X]) : Y.y (aeval 𝓑.t q) = aeval (coordImpl Y) (q.map (algebraMap k P.L)) := by
  rw [aeval_map_algebraMap, ← aeval_algHom_apply]
  rfl

theorem mulEqAeval_7 (l l' : Fin (𝓑.m + 1)) : Y.y (𝓑.ω l) * Y.y (𝓑.ω l') =
    ∑ a, aeval (coordImpl Y) ((𝓑.table l l' a).map (algebraMap k P.L)) * Y.y (𝓑.ω a) := by
  rw [← map_mul, 𝓑.mul_eq, map_sum]
  simp [aevalIdentity_505]

theorem LamMatrixDetCondition.mul {f g : Y.E} (hf : LamMatrixDetCondition Y f) (hg : LamMatrixDetCondition Y g) :
    LamMatrixDetCondition Y (f * g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  rw [sum_mul_sum]
  refine LamMatrixDetCondition.mprInProof _ fun l _ => LamMatrixDetCondition.mprInProof _ fun l' _ => ?_
  have : aeval (coordImpl Y) (a l) * Y.y (𝓑.ω l) * (aeval (coordImpl Y) (b l') * Y.y (𝓑.ω l')) =
      aeval (coordImpl Y) (a l * b l') * (Y.y (𝓑.ω l) * Y.y (𝓑.ω l')) := by
    rw [map_mul]; ring
  rw [this, mulEqAeval_7]
  exact (LamMatrixDetCondition.mprInProof _ fun a _ => (singleSingleApply_2 a).aevalCoord_2 _).aevalCoord_2 _

theorem aevalIdentity_221 (j : 𝓑.CardCarrier ⊕ ι) (h : P.L[X]) : ∃ h' : P.L[X], Y.pd j (aeval (coordImpl Y) h) = aeval (coordImpl Y) h' := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', by simp [hp', hq']⟩
  | monomial n c =>
    refine ⟨monomial n (P.pd j c), ?_⟩
    have hU : Y.pd j (coordImpl Y) = 0 := Y.hValueEqZero_5 j _
    simp [aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, hU, Y.hAlgebraMapIdentity_2, mul_comm]

theorem LamMatrixDetCondition.pderivEqTotalDegree {f : Y.E} (hf : LamMatrixDetCondition Y f) (j : 𝓑.CardCarrier ⊕ ι) : LamMatrixDetCondition Y (Y.pd j f) := by
  obtain ⟨a, rfl⟩ := hf
  rw [map_sum]
  refine LamMatrixDetCondition.mprInProof _ fun l _ => ?_
  obtain ⟨h', hh'⟩ := aevalIdentity_221 (Y := Y) j (a l)
  rw [Derivation.leibniz, Y.hValueEqZero_5, smul_zero, zero_add, hh', smul_eq_mul, mul_comm]
  exact (singleSingleApply_2 l).aevalCoord_2 _

variable (Y) in
def funcGtCardIdentity (e : ℕ) : Subalgebra P.L Y.E where
  carrier := {f | ∃ h : P.L[X], h.eval (e : P.L) ≠ 0 ∧ LamMatrixDetCondition Y (aeval (coordImpl Y) h * f)}
  mul_mem' := by
    rintro f g ⟨h, hh, hf⟩ ⟨h', hh', hg⟩
    refine ⟨h * h', by simp [hh, hh'], ?_⟩
    have := hf.mul hg
    rwa [map_mul, mul_mul_mul_comm]
  add_mem' := by
    rintro f g ⟨h, hh, hf⟩ ⟨h', hh', hg⟩
    refine ⟨h * h', by simp [hh, hh'], ?_⟩
    have := (hf.aevalCoord_2 h').add (hg.aevalCoord_2 h)
    convert this using 1
    simp only [map_mul]
    ring
  algebraMap_mem' c := ⟨1, by simp, by simpa using aevalCoord_3 (Y := Y) (C c)⟩

theorem LamMatrixDetCondition.intermediateFieldGt {f g : Y.E} (hf : LamMatrixDetCondition Y f) (hg : LamMatrixDetCondition Y g) :
    LamMatrixDetCondition Y (f - g) := by
  have := hf.add (hg.aevalCoord_2 (-1))
  simpa [sub_eq_add_neg] using this

theorem fMembership_58 {e : ℕ} {f : Y.E} (hf : LamMatrixDetCondition Y f) : f ∈ funcGtCardIdentity Y e :=
  ⟨1, by simp, by simpa using hf⟩

theorem hhAevalIdentityMem {e : ℕ} (j : 𝓑.CardCarrier ⊕ ι) {f : Y.E} (hf : f ∈ funcGtCardIdentity Y e) : Y.pd j f ∈ funcGtCardIdentity Y e := by
  obtain ⟨h, hh, hb⟩ := hf
  obtain ⟨h', hh'⟩ := aevalIdentity_221 (Y := Y) j h
  refine ⟨h * h, by simp [hh], ?_⟩
  have := ((hb.pderivEqTotalDegree j).aevalCoord_2 h).intermediateFieldGt (hb.aevalCoord_2 h')
  convert this using 1
  rw [Derivation.leibniz, hh', smul_eq_mul, smul_eq_mul, map_mul]
  ring

variable (Y) in
def coordAevalCoord (e : ℕ) : funcGtCardIdentity Y e := ⟨coordImpl Y, fMembership_58 (by simpa using aevalCoord_3 (Y := Y) X)⟩

variable (Y) in
def fMembership_32 (e : ℕ) (l : Fin (𝓑.m + 1)) : funcGtCardIdentity Y e := ⟨Y.y (𝓑.ω l), fMembership_58 (singleSingleApply_2 l)⟩

theorem polynomialIdentity_6 {e : ℕ} (q : P.L[X]) : ((aeval (coordAevalCoord Y e) q : funcGtCardIdentity Y e) : Y.E) = aeval (coordImpl Y) q :=
  (aeval_algHom_apply (funcGtCardIdentity Y e).val (coordAevalCoord Y e) q).symm.trans rfl

variable (Y) in
def idealMvPolynomial_14 (e : ℕ) : Ideal (funcGtCardIdentity Y e) := Ideal.span {coordAevalCoord Y e - (e : funcGtCardIdentity Y e)}

variable (Y) in
abbrev MatrixCarrier_5 (e : ℕ) : Type := funcGtCardIdentity Y e ⧸ idealMvPolynomial_14 Y e

variable (Y) in
def reduce (e : ℕ) : funcGtCardIdentity Y e →ₐ[P.L] MatrixCarrier_5 Y e := Ideal.Quotient.mkₐ P.L (idealMvPolynomial_14 Y e)

theorem reduceIdentity_9 (e : ℕ) : reduce Y e (coordAevalCoord Y e) = (e : MatrixCarrier_5 Y e) := by
  have h : reduce Y e (coordAevalCoord Y e - (e : funcGtCardIdentity Y e)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sub, map_natCast, sub_eq_zero] at h
  exact h

theorem reduceEqAlgebraMap (e : ℕ) (q : P.L[X]) :
    reduce Y e (aeval (coordAevalCoord Y e) q) = algebraMap P.L (MatrixCarrier_5 Y e) (q.eval (e : P.L)) := by
  rw [← aeval_algHom_apply, reduceIdentity_9, ← map_natCast (algebraMap P.L (MatrixCarrier_5 Y e)),
    aeval_algebraMap_apply, coe_aeval_eq_eval]

variable (Y) in
def reduceInProof_4 (e : ℕ) (l : Fin (𝓑.m + 1)) : MatrixCarrier_5 Y e := reduce Y e (fMembership_32 Y e l)

theorem reduceEqEval (e : ℕ) (x : funcGtCardIdentity Y e) (a : Fin (𝓑.m + 1) → P.L[X])
    (hx : (x : Y.E) = ∑ l, aeval (coordImpl Y) (a l) * Y.y (𝓑.ω l)) :
    reduce Y e x = ∑ l, (a l).eval (e : P.L) • reduceInProof_4 Y e l := by
  have : x = ∑ l, aeval (coordAevalCoord Y e) (a l) * fMembership_32 Y e l := by
    apply Subtype.ext
    simp [hx, polynomialIdentity_6, fMembership_32]
  rw [this, map_sum]
  simp [reduceEqAlgebraMap, reduceInProof_4, Algebra.smul_def]

theorem topLeSubmodule_11 (e : ℕ) : ⊤ ≤ Submodule.span P.L (Set.range (reduceInProof_4 Y e)) := by
  rintro z -
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨h, hh, a, ha⟩ := x.2
  have hr := reduceEqEval e (aeval (coordAevalCoord Y e) h * x) a (by simpa [polynomialIdentity_6] using ha)
  rw [map_mul, reduceEqAlgebraMap, ← Algebra.smul_def] at hr
  have : Ideal.Quotient.mk _ x = reduce Y e x := rfl
  rw [this, ← inv_smul_smul₀ hh (reduce Y e x), hr]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))

theorem linearIndependentReduce (e : ℕ) : LinearIndependent P.L (reduceInProof_4 Y e) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have hmem : (∑ l, c l • fMembership_32 Y e l) ∈ idealMvPolynomial_14 Y e := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change reduce Y e _ = 0
    simpa [map_sum, map_smul, reduceInProof_4] using hc
  obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨h, hh, a, ha⟩ := o.2
  have ho' : (o : Y.E) * (coordImpl Y - e) = ∑ l, c l • Y.y (𝓑.ω l) := by
    simpa [coordAevalCoord, fMembership_32] using congrArg Subtype.val ho
  have hz := valueEqZero_56 Y (fun l => h * C (c l) - (X - C (e : P.L)) * a l) (by
    calc _ = aeval (coordImpl Y) h * ((o : Y.E) * (coordImpl Y - e)) -
          (coordImpl Y - e) * (aeval (coordImpl Y) h * o) := by
            rw [ho', ha, mul_sum, mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun l _ => ?_
            simp [Algebra.smul_def]
            ring
      _ = 0 := by ring) l
  have := congrArg (eval (e : P.L)) hz
  simpa [hh] using this

variable (Y) in
def basisInProof (e : ℕ) : Basis (Fin (𝓑.m + 1)) P.L (MatrixCarrier_5 Y e) :=
  Basis.mk (linearIndependentReduce e) (topLeSubmodule_11 e)

variable (Y) in
def matrixInProof_562 (e : ℕ) : funcGtCardIdentity Y e →ₐ[P.L] Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L :=
  (Algebra.leftMulMatrix (basisInProof Y e)).comp (reduce Y e)

theorem basisEqReduce (e : ℕ) (l : Fin (𝓑.m + 1)) : basisInProof Y e l = reduceInProof_4 Y e l :=
  Basis.mk_apply _ _ _

theorem basisIdentity_4 (e : ℕ) (c : Fin (𝓑.m + 1) → P.L) (a : Fin (𝓑.m + 1)) :
    (basisInProof Y e).repr (∑ i, c i • reduceInProof_4 Y e i) a = c a := by
  simp_rw [← basisEqReduce]
  rw [Basis.repr_sum_self]

theorem matrixEqBasis (e : ℕ) (f : funcGtCardIdentity Y e) (a b : Fin (𝓑.m + 1)) :
    matrixInProof_562 Y e f a b = (basisInProof Y e).repr (reduce Y e (f * fMembership_32 Y e b)) a := by
  simp [matrixInProof_562, Algebra.leftMulMatrix_eq_repr_mul, basisEqReduce, reduceInProof_4]

theorem smulDefDerivationEq (j : 𝓑.CardCarrier ⊕ ι) (c : P.L) (i : Fin (𝓑.m + 1)) :
    Y.pd j (c • Y.y (𝓑.ω i)) = P.pd j c • Y.y (𝓑.ω i) := by
  rw [Algebra.smul_def, Derivation.leibniz, Y.hValueEqZero_5, Y.hAlgebraMapIdentity_2]
  simp [Algebra.smul_def, mul_comm]

theorem reduceIdentity_12 (e : ℕ) (j : 𝓑.CardCarrier ⊕ ι) (x : funcGtCardIdentity Y e) (c : Fin (𝓑.m + 1) → P.L)
    (hx : reduce Y e x = ∑ i, c i • reduceInProof_4 Y e i) :
    reduce Y e ⟨Y.pd j x, hhAevalIdentityMem j x.2⟩ = ∑ i, P.pd j (c i) • reduceInProof_4 Y e i := by
  have h0 : x - ∑ i, c i • fMembership_32 Y e i ∈ idealMvPolynomial_14 Y e := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change reduce Y e _ = 0
    simp [map_sum, map_smul, hx, reduceInProof_4]
  obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.mp h0
  have ho' : (o : Y.E) * (coordImpl Y - e) = x - ∑ i, c i • Y.y (𝓑.ω i) := by
    simpa [coordAevalCoord, fMembership_32] using congrArg Subtype.val ho
  have hd := congrArg (Y.pd j) ho'
  have hU : Y.pd j (coordImpl Y - e) = 0 := by simp [coordImpl, Y.hValueEqZero_5]
  rw [Derivation.leibniz, hU, smul_zero, zero_add, map_sub, map_sum, smul_eq_mul] at hd
  simp only [smulDefDerivationEq] at hd
  have h1 : (⟨Y.pd j x, hhAevalIdentityMem j x.2⟩ : funcGtCardIdentity Y e) - ∑ i, P.pd j (c i) • fMembership_32 Y e i =
      ⟨Y.pd j o, hhAevalIdentityMem j o.2⟩ * (coordAevalCoord Y e - e) := by
    apply Subtype.ext
    simp [coordAevalCoord, fMembership_32]
    linear_combination -hd
  have h2 : reduce Y e ((⟨Y.pd j x, hhAevalIdentityMem j x.2⟩ : funcGtCardIdentity Y e) -
      ∑ i, P.pd j (c i) • fMembership_32 Y e i) = 0 := by
    rw [h1]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  rw [map_sub, sub_eq_zero, map_sum] at h2
  simpa [reduceInProof_4] using h2

theorem matrixIdentity_615 (e : ℕ) (j : 𝓑.CardCarrier ⊕ ι) (f : funcGtCardIdentity Y e) :
    matrixInProof_562 Y e ⟨Y.pd j f, hhAevalIdentityMem j f.2⟩ = (matrixInProof_562 Y e f).map (P.pd j) := by
  ext a b
  rw [Matrix.map_apply, matrixEqBasis, matrixEqBasis]
  set c := fun i => (basisInProof Y e).repr (reduce Y e (f * fMembership_32 Y e b)) i with hCEqAdd
  have hc : reduce Y e (f * fMembership_32 Y e b) = ∑ i, c i • reduceInProof_4 Y e i := by
    conv_lhs => rw [← (basisInProof Y e).sum_repr (reduce Y e (f * fMembership_32 Y e b))]
    simp [c, basisEqReduce]
  have hd := reduceIdentity_12 e j (f * fMembership_32 Y e b) c hc
  have : (⟨Y.pd j ((f * fMembership_32 Y e b : funcGtCardIdentity Y e) : Y.E), hhAevalIdentityMem j (f * fMembership_32 Y e b).2⟩ :
      funcGtCardIdentity Y e) = ⟨Y.pd j f, hhAevalIdentityMem j f.2⟩ * fMembership_32 Y e b :=
    Subtype.ext (by simp [Derivation.leibniz, fMembership_32, Y.hValueEqZero_5, mul_comm])
  rw [this] at hd
  rw [hd, basisIdentity_4]

theorem subNeZero_21 (e : ℕ) (p : 𝓑.CardCarrier ⊕ ι) : (e : P.L) - P.x p 𝓑.t ≠ 0 := by
  intro h
  rw [sub_eq_zero, ← map_natCast (algebraMap k P.L), ← (P.x p).commutes] at h
  apply 𝓑.transcendental
  rw [← (P.x p).toRingHom.injective h]
  exact isAlgebraic_algebraMap _

theorem aevalIffEqAeval (p : 𝓑.CardCarrier ⊕ ι) : Y.aevalIff_4 p = aeval (coordImpl Y) (X - C (P.x p 𝓑.t)) := by
  simp [EtaleCoordinatesCoordConstPrimesData.aevalIff_4, coordImpl]

theorem aevalIffNeZero (p : 𝓑.CardCarrier ⊕ ι) : Y.aevalIff_4 p ≠ 0 := by
  intro h
  rw [aevalIffEqAeval] at h
  have := valueEqZero_56 Y (Pi.single 0 (X - C (P.x p 𝓑.t)))
    (by simpa [Pi.single_apply, apply_ite (aeval (coordImpl Y)), ite_mul, oneIdentity_398] using h) 0
  exact X_sub_C_ne_zero _ (by simpa using this)

theorem aevalIffEqDual (p : 𝓑.CardCarrier ⊕ ι) :
    Y.aevalIff_4 p * Y.kernel p = ∑ l, P.x p (𝓑.dual l) • Y.y (𝓑.ω l) := by
  rw [EtaleCoordinatesCoordConstPrimesData.kernel, mul_div_cancel₀ _ (aevalIffNeZero p)]

theorem kernelMembership (e : ℕ) (p : 𝓑.CardCarrier ⊕ ι) : Y.kernel p ∈ funcGtCardIdentity Y e := by
  refine ⟨X - C (P.x p 𝓑.t), by simpa using subNeZero_21 (P := P) e p, ?_⟩
  rw [← aevalIffEqAeval, aevalIffEqDual]
  refine LamMatrixDetCondition.mprInProof _ fun l _ => ?_
  rw [Algebra.smul_def, ← aeval_C (coordImpl Y)]
  exact (singleSingleApply_2 l).aevalCoord_2 _

variable (Y) in
def kernelKernelMembership (e : ℕ) (p : 𝓑.CardCarrier ⊕ ι) : funcGtCardIdentity Y e := ⟨Y.kernel p, kernelMembership e p⟩

theorem reduceIdentity_8 (e : ℕ) (p : 𝓑.CardCarrier ⊕ ι) : reduce Y e (kernelKernelMembership Y e p) =
    reduce Y e (((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • fMembership_32 Y e l) := by
  have h : aeval (coordAevalCoord Y e) (X - C (P.x p 𝓑.t)) * kernelKernelMembership Y e p = ∑ l, P.x p (𝓑.dual l) • fMembership_32 Y e l := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, polynomialIdentity_6, kernelKernelMembership, fMembership_32]
    rw [← aevalIffEqAeval, aevalIffEqDual]
    simp
  have h' := congrArg (reduce Y e) h
  rw [map_mul, reduceEqAlgebraMap, ← Algebra.smul_def] at h'
  rw [map_smul, ← h', smul_smul, eval_sub, eval_X, eval_C,
    inv_mul_cancel₀ (subNeZero_21 e p), one_smul]

theorem matrixEqAeval_7 (e : ℕ) (l a b : Fin (𝓑.m + 1)) :
    matrixInProof_562 Y e (fMembership_32 Y e l) a b = aeval (e : P.L) (𝓑.table l b a) := by
  rw [matrixEqBasis, reduceEqEval e _ (fun c => (𝓑.table l b c).map (algebraMap k P.L))
    (by simp [fMembership_32, mulEqAeval_7]), basisIdentity_4,
    eval_map_algebraMap]

theorem matrixEqDual (e : ℕ) (p : 𝓑.CardCarrier ⊕ ι) : matrixInProof_562 Y e (kernelKernelMembership Y e p) =
    ((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • matrixInProof_562 Y e (fMembership_32 Y e l) := by
  have : matrixInProof_562 Y e (kernelKernelMembership Y e p) =
      matrixInProof_562 Y e (((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • fMembership_32 Y e l) := by
    simp only [matrixInProof_562, AlgHom.comp_apply, reduceIdentity_8]
  rw [this, map_smul, map_sum]
  simp only [map_smul]

theorem aevalMembership_21 (e : ℕ) (p : 𝓑.CardCarrier ⊕ ι) (q : k[X]) : aeval (e : P.L) q ∈ P.intermediateFieldGt {p} := by
  rw [← map_natCast (algebraMap k P.L), aeval_algebraMap_apply]
  exact IntermediateField.algebraMap_mem _ _

theorem singleMemAntidiagonalTupleMem (p : 𝓑.CardCarrier ⊕ ι) (f : K) : P.x p f ∈ P.intermediateFieldGt {p} :=
  IntermediateField.subset_adjoin k _ (Set.mem_biUnion (Set.mem_singleton p) ⟨f, rfl⟩)

theorem matrixMembership_39 (e : ℕ) (p : 𝓑.CardCarrier ⊕ ι) (a b : Fin (𝓑.m + 1)) :
    matrixInProof_562 Y e (kernelKernelMembership Y e p) a b ∈ P.intermediateFieldGt {p} := by
  rw [matrixEqDual, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine mul_mem (inv_mem (sub_mem (IntermediateField.natCast_mem _ _) (singleMemAntidiagonalTupleMem p _))) (sum_mem fun l _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, matrixEqAeval_7]
  exact mul_mem (singleMemAntidiagonalTupleMem p _) (aevalMembership_21 e p _)

theorem algebraMapEqAeval_5 (q : k[X]) :
    algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) q) = aeval 𝓑.t q := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem traceEqAeval_22 (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l) = aeval (AdjoinSimple.gen k 𝓑.t) (∑ a, 𝓑.table l a a) := by
  rw [Algebra.trace_eq_matrix_trace 𝓑.ω, Matrix.trace, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, 𝓑.mul_eq]
  have : ∑ c, aeval 𝓑.t (𝓑.table l a c) * 𝓑.ω c =
      ∑ c, aeval (AdjoinSimple.gen k 𝓑.t) (𝓑.table l a c) • 𝓑.ω c := by
    refine sum_congr rfl fun c _ => ?_
    rw [Algebra.smul_def, algebraMapEqAeval_5]
  rw [this, Basis.repr_sum_self]

theorem traceEqAdd (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l) = if l = 0 then ((𝓑.m + 1 : ℕ) : k⟮𝓑.t⟯) else 0 := by
  split_ifs with h
  · subst h
    rw [𝓑.hOneIdentity_2, ← map_one (algebraMap k⟮𝓑.t⟯ K), Algebra.trace_algebraMap,
      Module.finrank_eq_card_basis 𝓑.ω]
    simp
  · exact 𝓑.algebraMapEqAeval_2 l h

theorem prodEqSum_6 (l : Fin (𝓑.m + 1)) :
    ∑ a, 𝓑.table l a a = if l = 0 then ((𝓑.m + 1 : ℕ) : k[X]) else 0 := by
  apply injectiveAeval_3 (𝓑 := 𝓑)
  rw [← traceEqAeval_22, traceEqAdd]
  split_ifs <;> simp

variable [CharZero k]

theorem dualEqOne_4 : 𝓑.dual 0 * ((𝓑.m + 1 : ℕ) : K) = 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have : Algebra.IsSeparable k⟮𝓑.t⟯ K := Algebra.IsSeparable.of_integral _ _
  rw [← sub_eq_zero]
  refine (traceForm_nondegenerate k⟮𝓑.t⟯ K).1 _ fun n => ?_
  have h : Algebra.traceForm k⟮𝓑.t⟯ K (𝓑.dual 0 * ((𝓑.m + 1 : ℕ) : K) - 1) = 0 := by
    refine 𝓑.ω.ext fun l => ?_
    have hc : ((𝓑.m + 1 : ℕ) : K) = algebraMap k⟮𝓑.t⟯ K ((𝓑.m + 1 : ℕ) : k⟮𝓑.t⟯) := by simp
    rw [Algebra.traceForm_apply, LinearMap.zero_apply, sub_mul, one_mul, map_sub, hc,
      mul_assoc, mul_comm, mul_assoc, ← Algebra.smul_def, LinearMap.map_smul,
      𝓑.traceEqRepr, traceEqAdd]
    split_ifs <;> simp
  exact LinearMap.congr_fun h n

theorem matrixEqSub_3 (e : ℕ) (p : 𝓑.CardCarrier ⊕ ι) :
    (matrixInProof_562 Y e (kernelKernelMembership Y e p)).trace = ((e : P.L) - P.x p 𝓑.t)⁻¹ := by
  have h : ∀ l, (matrixInProof_562 Y e (fMembership_32 Y e l)).trace = if l = 0 then ((𝓑.m + 1 : ℕ) : P.L) else 0 := by
    intro l
    simp only [Matrix.trace, Matrix.diag_apply, matrixEqAeval_7]
    rw [← map_sum, prodEqSum_6]
    split_ifs <;> simp
  rw [matrixEqDual, Matrix.trace_smul, Matrix.trace_sum]
  have hd : P.x p (𝓑.dual 0) * ((𝓑.m + 1 : ℕ) : P.L) = 1 := by
    rw [← map_natCast (P.x p), ← map_mul, dualEqOne_4, map_one]
  simp only [Matrix.trace_smul, h, smul_eq_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [hd, mul_one]

end MatrixInProof_4

theorem matrixInProof_578 : MatrixInProof_4 := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e
  exact ⟨{
    O := MatrixInProof_4.funcGtCardIdentity Y e
    mat := MatrixInProof_4.matrixInProof_562 Y e
    intermediateFieldAlgebraicNumbers := fun j _ hf => MatrixInProof_4.hhAevalIdentityMem j hf
    hMatIdentity := fun j f => MatrixInProof_4.matrixIdentity_615 e j f
    hKernelMembership := fun p => MatrixInProof_4.kernelMembership e p
    hMatMembership := fun p a b => MatrixInProof_4.matrixMembership_39 e p a b
    hMatEqSub := fun p => MatrixInProof_4.matrixEqSub_3 e p }⟩

end Corollaries.Curves
