module
public import P.EffectiveHeightBounds.WittMinpolySplitting.DepthSplitting
public import P.EffectiveHeightBounds.WittVectorHeights.VerschiebungWittVector

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials depthInProof

variable {𝒞 : Cone} {d₀ d' : ℕ}

section Universal

variable (𝒞 d₀ d') (K : Type) [CommRing K]

abbrev MvPolynomialElimInrCarrier : Type := MvPolynomial (elimInr (depthInProof_3 𝒞 d₀ d') ⊕ Bool) K

variable {𝒞 d₀ d'}

def inlInProof_27 (t : depthInProof 𝒞 d₀ d') (l : ℕ) (hl : l < 2) : MvPolynomialElimInrCarrier 𝒞 d₀ d' K :=
  X (Sum.inl ⟨(t, l), hl⟩)

def mvPolynomialInProof_235 : MvPolynomialElimInrCarrier 𝒞 d₀ d' K := X (Sum.inr false)

def inrInProof_8 : MvPolynomialElimInrCarrier 𝒞 d₀ d' K := X (Sum.inr true)

def inlInr_60 (t : depthInProof 𝒞 d₀ d') : MvPolynomialElimInrCarrier 𝒞 d₀ d' K :=
  inlInProof_27 K t 0 (by norm_num) * inrInProof_8 K

def inlInr_62 (p : ℕ) (c : Bool) (t : depthInProof 𝒞 d₀ d') : MvPolynomialElimInrCarrier 𝒞 d₀ d' K :=
  inlInProof_27 K t 1 (by norm_num) * inrInProof_8 K ^ p -
    inlInProof_27 K t 0 (by norm_num) ^ p * inlInProof_27 K (den c) 1 (by norm_num) * inrInProof_8 K ^ (2 * p)

def evalCastRingHom_2 (c : Bool) : mvPolynomialInProof_47 𝒞 d₀ d' →+* MvPolynomialElimInrCarrier 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _) fun t => if inlInr_7 c t then inlInr_60 K t else 0

def aevalElim_11 {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [Algebra K S] (c : Bool)
    (x : Pt p (depthInProof 𝒞 d₀ d') S) (r : S) : MvPolynomialElimInrCarrier 𝒞 d₀ d' K →ₐ[K] S :=
  aeval (Sum.elim (fun v => (x v.1.1).coeff v.1.2)
    fun u => if u then ((x (den c)).coeff 0)⁻¹ else r)

def evalMvPolynomial_4 (c : Bool) : MvPolynomialElimInrCarrier 𝒞 d₀ d' K :=
  ((polynomialMvPolynomial_15 c).map (evalCastRingHom_2 K c)).eval (mvPolynomialInProof_235 K)

def polynomialDerivative_3 (c : Bool) : MvPolynomialElimInrCarrier 𝒞 d₀ d' K :=
  ((Polynomial.derivative (polynomialMvPolynomial_18 c)).map (evalCastRingHom_2 K c)).eval (evalMvPolynomial_4 K c)

def polynomialInProof_26 (c : Bool) (a : 𝒞.θ) : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d') :=
  ∑ k : Fin d₀, Polynomial.C (X (inlInr_35 c a k)) * Polynomial.X ^ (k : ℕ)

def mvPolynomialInProof_310 (p : ℕ) [Fact p.Prime] (d : ℕ) :
    MvPolynomial ((Fin (d + 1) ⊕ Fin (d + 1)) ⊕ Unit) ℤ :=
  Classical.choose (mvPolynomialInProof_266 d p)

def inlInrMinpolyInl (c : Bool) (k : Fin (d₀ + 1)) : MvPolynomialElimInrCarrier 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then inlInr_60 K (minpolyInl c ⟨k, h⟩) else 1

def inlInrMinpolyInl_2 (p : ℕ) (c : Bool) (k : Fin (d₀ + 1)) : MvPolynomialElimInrCarrier 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then inlInr_62 K p c (minpolyInl c ⟨k, h⟩) else 0

def inlInr_53 (c : Bool) (a : 𝒞.θ) (k : Fin (d₀ + 1)) : MvPolynomialElimInrCarrier 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then inlInr_60 K (inlInr_35 c a ⟨k, h⟩) else 0

def inlInr_56 (p : ℕ) (c : Bool) (a : 𝒞.θ) (k : Fin (d₀ + 1)) : MvPolynomialElimInrCarrier 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then inlInr_62 K p c (inlInr_35 c a ⟨k, h⟩) else 0

def evalCastRingHom_5 (p : ℕ) [Fact p.Prime] (c : Bool) : MvPolynomialElimInrCarrier 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _)
    (Sum.elim (Sum.elim (inlInrMinpolyInl K c) (inlInrMinpolyInl_2 K p c)) fun _ => evalMvPolynomial_4 K c) (mvPolynomialInProof_310 p d₀)

def evalCastRingHom_3 (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) : MvPolynomialElimInrCarrier 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _)
    (Sum.elim (Sum.elim (inlInr_53 K c a) (inlInr_56 K p c a)) fun _ => evalMvPolynomial_4 K c)
    (mvPolynomialInProof_310 p d₀)

def polynomialEval_2 (c : Bool) (a : 𝒞.θ) : MvPolynomialElimInrCarrier 𝒞 d₀ d' K :=
  ((polynomialInProof_26 c a).map (evalCastRingHom_2 K c)).eval (evalMvPolynomial_4 K c)

def polynomialDerivative_4 (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) : MvPolynomialElimInrCarrier 𝒞 d₀ d' K :=
  (((Polynomial.derivative (polynomialInProof_26 c a)).map (evalCastRingHom_2 K c)).eval (evalMvPolynomial_4 K c)) ^ p *
      -evalCastRingHom_5 K p c + polynomialDerivative_3 K c ^ p * evalCastRingHom_3 K p c a

def evalMvPolynomial_3 (c : Bool) (j : 𝒞.η) : MvPolynomialElimInrCarrier 𝒞 d₀ d' K :=
  ((polynomialMvPolynomial_21 fun k => X (inlInr_29 c j k)).map (evalCastRingHom_2 K c)).eval (mvPolynomialInProof_235 K)

def evalMvPolynomial_5 (c : Bool) (f : 𝒞.Φ) : MvPolynomialElimInrCarrier 𝒞 d₀ d' K :=
  ((polynomialMvPolynomial_20 c f).map (evalCastRingHom_2 K c)).eval (mvPolynomialInProof_235 K)

def sumInProof_11 {ι : Type} {dep : ι → ℕ} (m : elimInr dep →₀ ℕ) : ℕ :=
  m.sum fun v k => v.1.2 * k

def mvPolynomialElimInr_6 {ι : Type} {dep : ι → ℕ} (g : ℕ) (P : idealMvPowerSeries K dep) :
    MvPolynomial (elimInr dep ⊕ Unit) K :=
  ∑ m ∈ P.support,
    monomial (m.mapDomain Sum.inl + Finsupp.single (Sum.inr ()) (g - sumInProof_11 m))
      (P.coeff m)

def elimInrDepth (p : ℕ) [Fact p.Prime] (c : Bool) :
    elimInr 𝒞.depth ⊕ Unit → MvPolynomialElimInrCarrier 𝒞 d₀ d' K :=
  Sum.elim (fun v => Sum.elim (fun a => if v.1.2 = 0 then polynomialEval_2 K c a else polynomialDerivative_4 K p c a)
    (fun j => evalMvPolynomial_3 K c j) v.1.1) fun _ => polynomialDerivative_3 K c ^ p

def mvPolynomialInProof_67 (p : ℕ) [Fact p.Prime] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → idealMvPowerSeries K 𝒞.depth) : MvPolynomialElimInrCarrier 𝒞 d₀ d' K :=
  (∑ f, evalMvPolynomial_5 K c f ^ p * aeval (elimInrDepth K p c) (mvPolynomialElimInr_6 K g (P f))) ^ a *
    polynomialEval_2 K c a₀ ^ (p - a * b)

end Universal

section supportedInProof_7

variable (K : Type) [CommRing K]

def elimInr_73 (c : Bool) : Set (elimInr (depthInProof_3 𝒞 d₀ d') ⊕ Bool) :=
  {w | ∀ v, w = Sum.inl v → inlInProof_9 c v.1.1}

private theorem simpAllInProof_2 {c : Bool} {t : depthInProof 𝒞 d₀ d'}
    (h : inlInr_7 c t) : inlInProof_9 c t := by
  rcases t with ⟨c', _ | _⟩ | _ <;> simp_all [inlInr_7, inlInProof_9]

private theorem denInProof_10 (c : Bool) : inlInProof_9 c (den c : depthInProof 𝒞 d₀ d') := by
  simp [inlInProof_9, den]

private theorem supportedMembership_7 {c : Bool} {w : elimInr (depthInProof_3 𝒞 d₀ d') ⊕ Bool}
    (hw : w ∈ elimInr_73 c) :
    (X w : MvPolynomialElimInrCarrier 𝒞 d₀ d' K) ∈ supported K (elimInr_73 c) := by
  rw [supported_eq_adjoin_X]
  exact Algebra.subset_adjoin ⟨w, hw, rfl⟩

private theorem inlMemSupported {c : Bool} {t : depthInProof 𝒞 d₀ d'} (ht : inlInProof_9 c t) (l : ℕ)
    (hl : l < 2) :
    inlInProof_27 K t l hl ∈ supported K (elimInr_73 c) := by
  refine supportedMembership_7 K ?_
  intro v hvImpl
  cases hvImpl
  exact ht

private theorem inrIffRange (c : Bool) (u : Bool) :
    (X (Sum.inr u) : MvPolynomialElimInrCarrier 𝒞 d₀ d' K) ∈ supported K (elimInr_73 c) := by
  refine supportedMembership_7 K ?_
  intro v hvImpl
  cases hvImpl

private theorem inlInrMemSupported_2 {c : Bool} {t : depthInProof 𝒞 d₀ d'} (ht : inlInProof_9 c t) :
    inlInr_60 K t ∈ supported K (elimInr_73 c) :=
  Subalgebra.mul_mem _ (inlMemSupported K ht _ _) (inrIffRange K c true)

private theorem inlInrMemSupported (p : ℕ) {c : Bool} {t : depthInProof 𝒞 d₀ d'} (ht : inlInProof_9 c t) :
    inlInr_62 K p c t ∈ supported K (elimInr_73 c) := by
  unfold inlInr_62
  refine Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (inlMemSupported K ht _ _)
    (Subalgebra.pow_mem _ (inrIffRange K c true) _)) (Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (inlMemSupported K ht _ _) _)
        (inlMemSupported K (denInProof_10 c) _ _)) (Subalgebra.pow_mem _ (inrIffRange K c true) _))

private theorem evalMemSupported {σ : Type} {c : Bool} (F : MvPolynomial σ ℤ)
    (v : σ → MvPolynomialElimInrCarrier 𝒞 d₀ d' K)
    (hvImpl : ∀ i, v i ∈ supported K (elimInr_73 c)) :
    eval₂Hom (Int.castRingHom _) v F ∈ supported K (elimInr_73 c) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [coe_eval₂Hom, eval₂_C]
    exact Subalgebra.intCast_mem _ a
  | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
  | mul_X f i hf => rw [map_mul, coe_eval₂Hom, eval₂_X]; exact Subalgebra.mul_mem _ hf (hvImpl i)

private theorem polynomialMemSupported {σ : Type} {c : Bool} (F : MvPolynomial σ K)
    (v : σ → MvPolynomialElimInrCarrier 𝒞 d₀ d' K) (hvImpl : ∀ i, v i ∈ supported K (elimInr_73 c)) :
    aeval v F ∈ supported K (elimInr_73 c) := by
  have h : aeval v F ∈ (aeval v).range := ⟨F, rfl⟩
  rw [aeval_range] at h
  exact Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hvImpl i) h

private theorem supportedMembership_9 (c : Bool) (q : mvPolynomialInProof_47 𝒞 d₀ d') :
    evalCastRingHom_2 K c q ∈ supported K (elimInr_73 c) := by
  unfold evalCastRingHom_2
  refine evalMemSupported K q _ fun t => ?_
  split_ifs with h
  · exact inlInrMemSupported_2 K (simpAllInProof_2 h)
  · exact Subalgebra.zero_mem _

private theorem evalMemSupported_2 {c : Bool} (q : Polynomial (MvPolynomialElimInrCarrier 𝒞 d₀ d' K))
    (hq : ∀ n, q.coeff n ∈ supported K (elimInr_73 c)) {z : MvPolynomialElimInrCarrier 𝒞 d₀ d' K}
    (hz : z ∈ supported K (elimInr_73 c)) : q.eval z ∈ supported K (elimInr_73 c) := by
  rw [Polynomial.eval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun n _ => Subalgebra.mul_mem _ (hq n) (Subalgebra.pow_mem _ hz _)

private theorem evalMemSupported_3 (c : Bool) (q : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d'))
    {z : MvPolynomialElimInrCarrier 𝒞 d₀ d' K} (hz : z ∈ supported K (elimInr_73 c)) :
    (q.map (evalCastRingHom_2 K c)).eval z ∈ supported K (elimInr_73 c) :=
  evalMemSupported_2 K _ (fun n => by rw [Polynomial.coeff_map]; exact supportedMembership_9 K c _) hz

private theorem supportedElimInr_5 (c : Bool) : evalMvPolynomial_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈
    supported K (elimInr_73 c) :=
  evalMemSupported_3 K c _ (inrIffRange K c false)

private theorem supportedElimInr_3 (c : Bool) :
    polynomialDerivative_3 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈ supported K (elimInr_73 c) :=
  evalMemSupported_3 K c _ (supportedElimInr_5 K c)

private theorem supportedElimInr (p : ℕ) [Fact p.Prime] (c : Bool) :
    evalCastRingHom_5 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c ∈ supported K (elimInr_73 c) := by
  refine evalMemSupported K _ _ fun i => ?_
  rcases i with (k | k) | _
  · simp only [Sum.elim_inl, inlInrMinpolyInl]
    split_ifs
    · exact inlInrMemSupported_2 K (by simp [inlInProof_9, minpolyInl])
    · exact Subalgebra.one_mem _
  · simp only [Sum.elim_inl, Sum.elim_inr, inlInrMinpolyInl_2]
    split_ifs
    · exact inlInrMemSupported K p (by simp [inlInProof_9, minpolyInl])
    · exact Subalgebra.zero_mem _
  · exact supportedElimInr_5 K c

private theorem supportedElimInr_4 (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    evalCastRingHom_3 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c a ∈ supported K (elimInr_73 c) := by
  refine evalMemSupported K _ _ fun i => ?_
  rcases i with (k | k) | _
  · simp only [Sum.elim_inl, inlInr_53]
    split_ifs
    · exact inlInrMemSupported_2 K (by simp [inlInProof_9, inlInr_35])
    · exact Subalgebra.zero_mem _
  · simp only [Sum.elim_inl, Sum.elim_inr, inlInr_56]
    split_ifs
    · exact inlInrMemSupported K p (by simp [inlInProof_9, inlInr_35])
    · exact Subalgebra.zero_mem _
  · exact supportedElimInr_5 K c

private theorem supportedElimInr_2 (p : ℕ) [Fact p.Prime] (c : Bool) (w : elimInr 𝒞.depth ⊕ Unit) :
    elimInrDepth (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c w ∈ supported K (elimInr_73 c) := by
  rcases w with ⟨⟨a | j, l⟩, hl⟩ | _
  · show (if l = 0 then polynomialEval_2 K c a else polynomialDerivative_4 K p c a) ∈ _
    split_ifs
    · exact evalMemSupported_3 K c _ (supportedElimInr_5 K c)
    · exact Subalgebra.add_mem _ (Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ (evalMemSupported_3 K c _ (supportedElimInr_5 K c)) _)
        (Subalgebra.neg_mem _ (supportedElimInr K p c)))
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (supportedElimInr_3 K c) _) (supportedElimInr_4 K p c a))
  · exact evalMemSupported_3 K c _ (inrIffRange K c false)
  · exact Subalgebra.pow_mem _ (supportedElimInr_3 K c) _

private theorem mvPolynomialInProof_855 {p : ℕ} [Fact p.Prime] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → idealMvPowerSeries K 𝒞.depth) :
    mvPolynomialInProof_67 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p g a b a₀ c P ∈
      supported K (elimInr_73 c) := by
  unfold mvPolynomialInProof_67
  refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.sum_mem _ fun f _ => ?_) _)
    (Subalgebra.pow_mem _ (evalMemSupported_3 K c _ (supportedElimInr_5 K c)) _)
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (evalMemSupported_3 K c _ (inrIffRange K c false)) _)
    (polynomialMemSupported K _ _ (supportedElimInr_2 K p c))

end supportedInProof_7

section mulInverseCancel

variable (K : Type) [CommRing K]

def elimInr_87 (c : Bool) : elimInr (depthInProof_3 𝒞 d₀ d') := ⟨(den c, 0), by simp [depthInProof_3]⟩

def polynomialInProof_105 :
    MvPolynomialElimInrCarrier 𝒞 d₀ d' K →ₐ[K] Polynomial (Polynomial (idealMvPowerSeries K (depthInProof_3 𝒞 d₀ d'))) :=
  aeval (Sum.elim (fun v => Polynomial.C (Polynomial.C (X v)))
    fun u => if u then Polynomial.X else Polynomial.C Polynomial.X)

private theorem polynomialIdentity_116 (m : (elimInr (depthInProof_3 𝒞 d₀ d') ⊕ Bool) →₀ ℕ)
    (a : K) :
    polynomialInProof_105 K (monomial m a) = Polynomial.monomial (m (Sum.inr true))
      (Polynomial.monomial (m (Sum.inr false))
        (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) a)) := by
  conv_lhs => rw [← Finsupp.comapDomain_sumElim_comapDomain m]
  rw [polynomialInProof_105, aeval_monomial, Finsupp.prod_sumElim,
    Finsupp.prod_fintype (Finsupp.comapDomain Sum.inr m Sum.inr_injective.injOn) _ (by simp),
    Fintype.prod_bool]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Finsupp.comapDomain_apply,
    Bool.false_eq_true, ite_true, ite_false, ← Polynomial.C_mul_X_pow_eq_monomial, monomial_eq,
    map_mul, map_finsuppProd, map_pow, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  ring

private theorem polynomialEqSupport_11 (E : MvPolynomialElimInrCarrier 𝒞 d₀ d' K) (k : ℕ) :
    (polynomialInProof_105 K E).coeff k = ∑ m ∈ E.support, if m (Sum.inr true) = k then
      Polynomial.monomial (m (Sum.inr false))
        (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) (E.coeff m)) else 0 := by
  conv_lhs => rw [E.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [polynomialIdentity_116, Polynomial.coeff_monomial]

end mulInverseCancel

theorem mvPolynomialMembership_20 {p : ℕ} [Fact p.Prime] {g a b : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth} :
    ∀ w ∈ (mvPolynomialInProof_67 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
      (ResidueGeometry.PrimeFieldClosure p) p g a b a₀ c P).vars,
      ∀ v, w = Sum.inl v → inlInProof_9 c v.1.1 := by
  intro w hw v hvImpl
  exact (mem_supported.mp (mvPolynomialInProof_855 _ g a b a₀ c P)) hw v hvImpl

theorem natDegreeNeToRingHom {K : Type} [Field K] (c : Bool) (D : ℕ) (E : MvPolynomialElimInrCarrier 𝒞 d₀ d' K)
    (hE : ∀ u : Bool, degreeOf (Sum.inr u) E ≤ D)
    (hvImpl : ∀ w ∈ E.vars, ∀ v, w = Sum.inl v → inlInProof_9 c v.1.1) :
    ∃ H : Polynomial (idealMvPowerSeries K (depthInProof_3 𝒞 d₀ d')), H.natDegree ≤ D ∧
      (∀ k, ∀ v ∈ (H.coeff k).vars, inlInProof_9 c v.1.1) ∧
      ∀ {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [Algebra K S]
        (x : Pt p (depthInProof 𝒞 d₀ d') S) (r : S), (x (den c)).coeff 0 ≠ 0 →
        (H.map (ev K (depthInProof_3 𝒞 d₀ d') x).toRingHom).eval r =
          (x (den c)).coeff 0 ^ D * aevalElim_11 K c x r E := by
  classical
  set n : idealMvPowerSeries K (depthInProof_3 𝒞 d₀ d') := X (elimInr_87 c) with hn
  set Q := polynomialInProof_105 K E with hQ
  have hCoeffIdentity_96 : ∀ k, D < k → Q.coeff k = 0 := by
    intro k hk
    rw [hQ, polynomialEqSupport_11]
    refine Finset.sum_eq_zero fun m hm => ?_
    have h1 := monomial_le_degreeOf (Sum.inr true) hm
    have h2 := hE true
    rw [ite_eq_right (by omega)]
  have hDegreeEqWithBot : ∀ k, (Q.coeff k).natDegree ≤ D := by
    intro k
    rw [hQ, polynomialEqSupport_11]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    split_ifs
    · have h1 := monomial_le_degreeOf (Sum.inr false) hm
      have h2 := hE false
      exact (Polynomial.natDegree_monomial_le _).trans (by omega)
    · simp
  have hCoeffEqBy_33 : ∀ k j, ∀ v ∈ ((Q.coeff k).coeff j).vars, inlInProof_9 c v.1.1 := by
    intro k j v hValuationLtOne_3
    rw [hQ, polynomialEqSupport_11, Polynomial.finsetSum_coeff] at hValuationLtOne_3
    obtain ⟨m, hm, hValuationLtOne_3⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hValuationLtOne_3)
    split_ifs at hValuationLtOne_3 with h1
    · rw [Polynomial.coeff_monomial] at hValuationLtOne_3
      split_ifs at hValuationLtOne_3 with h2
      · obtain ⟨d, hd, hValuationPolynomial⟩ := (mem_vars_iff_mem_support v).mp hValuationLtOne_3
        have hds := support_monomial_subset hd
        rw [Finset.mem_singleton] at hds
        subst hds
        rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hValuationPolynomial
        have hw : Sum.inl v ∈ E.vars :=
          (mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hValuationPolynomial⟩
        exact hvImpl (Sum.inl v) hw v rfl
      · simp at hValuationLtOne_3
    · simp at hValuationLtOne_3
  refine ⟨∑ k ∈ Finset.range (D + 1), Q.coeff k * Polynomial.C (n ^ (D - k)), ?_, ?_, ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_mul_C_le _ _).trans (hDegreeEqWithBot k)
  · intro j v hvImpl
    rw [Polynomial.finsetSum_coeff] at hvImpl
    obtain ⟨k, _, hvImpl⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hvImpl)
    rw [Polynomial.coeff_mul_C] at hvImpl
    rcases Finset.mem_union.mp (vars_mul _ _ hvImpl) with hvImpl | hvImpl
    · exact hCoeffEqBy_33 k j v hvImpl
    · have hv2Impl := vars_pow _ _ hvImpl
      rw [hn, vars_X, Finset.mem_singleton] at hv2Impl
      subst hv2Impl
      exact denInProof_10 c
  · intro p _ S _ _ x r hn0Impl
    set φ := (ev K (depthInProof_3 𝒞 d₀ d') x).toRingHom with hφ
    have hsplit : (aevalElim_11 K c x r).toRingHom =
        (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom φ r) ((x (den c)).coeff 0)⁻¹).comp
          (polynomialInProof_105 K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [polynomialInProof_105, aevalElim_11, hφ, ev, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
      · rintro (v | u)
        · simp [polynomialInProof_105, aevalElim_11, hφ, ev]
        · cases u <;> simp [polynomialInProof_105, aevalElim_11, hφ, ev]
    have hEImpl : aevalElim_11 K c x r E = Polynomial.eval₂ (Polynomial.eval₂RingHom φ r)
        ((x (den c)).coeff 0)⁻¹ Q := by
      have := congrArg (fun h => h E) hsplit
      simpa using this
    have hNatDegreeIdentity_39 : Q.natDegree < D + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hCoeffIdentity_96)
    rw [hEImpl, Polynomial.eval₂_eq_sum_range' _ hNatDegreeIdentity_39, Polynomial.map_sum,
      Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hAddBound_22 : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hSSupIdentity : φ n = (x (den c)).coeff 0 := by
      simp only [hφ, hn, ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rfl
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map, map_pow, hSSupIdentity, pow_sub₀ _ hn0Impl hAddBound_22, Polynomial.coe_eval₂RingHom,
      inv_pow]
    ring

end Arithmetic.AbelianHeights
