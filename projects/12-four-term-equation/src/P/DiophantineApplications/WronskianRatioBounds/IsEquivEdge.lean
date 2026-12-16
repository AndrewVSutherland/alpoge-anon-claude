import P.DiophantineApplications.WronskianRatioBounds.AlgebraMapIdentity
import P.DiophantineApplications.WronskianRatioBounds.PowBoundOneBound
import P.DiophantineApplications.WronskianRatioBounds.NormedFieldDerivationCondition
import P.DiophantineApplications.WronskianRatioBounds.MvPolynomialHaveI3
import P.DiophantineApplications.WronskianRatioBounds.FieldIdentity

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

def binaryPolynomialBinaryPolynomial_4.NormedFieldIsUltrametricDist_2 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (X L : Γ) (mvPolynomialInProof : K),
  FourTermEighthPowers.SubMatrixRelEqCases D b → InfDetFinDimData K S.finsuppStrictBound → Nonempty S.Dir → FourTermEighthPowers.Flat S b X → FourTermEighthPowers.EtaleCoordinatesCondition_4 S b L →
  S.finsuppStrictBound (algebraMap K F mvPolynomialInProof) = L → ∃ c : K, ‖c‖ = 1 ∧ MaxMvPolynomialCondition D b mvPolynomialInProof c S.finsuppStrictBound ∧ ∀ d, MaxMvPolynomialCondition D b mvPolynomialInProof c (S.w d)

theorem univImage_27 {F : Type} [Field F] (N : ℕ) (L : List F) : (univImage N L).Finite := by
  refine ((Set.Finite.pi' fun _ : Fin L.length => Set.finite_Icc (-(N : ℤ)) N).image
    fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F} {T T' : (F → F) → Set F}
theorem finiteIUnionToFinite (a : Fin 4 → F) : (FourTermEighthPowers.algebraMapIdentity D a).Finite := by
  refine (Set.finite_iUnion fun q : Fin 4 × Fin 4 => Set.toFinite
    ({a q.1, a q.1 ^ 8 + a q.2 ^ 8, a q.1 ^ 8 - a q.2 ^ 8, coordinateWronskian D a q.1 q.2} : Set F)).subset ?_
  rintro g ⟨i, j, h⟩
  exact Set.mem_iUnion.2 ⟨(i, j), h⟩
def finiteRoot (C : Complex 2 K F D B T) (h : ∀ δ, T' δ ⊆ T δ) : Complex 2 K F D B T' where
  V := C.V
  finite := C.finite
  root := C.root
  S := C.S
  Edge := C.Edge
  symm := C.symm
  kinds x d := (C.kinds x d).imp id (Or.imp id fun ⟨n, hn, u, a1, a2, a3, a4Impl, ackBound_2⟩ =>
    ⟨n, hn, u, a1, a2, a3, a4Impl, fun g hg => ackBound_2 g (h _ hg)⟩)
  edge e e' he := ⟨(C.edge e e' he).1, (C.edge e e' he).2.imp fun _ b => ⟨b.1, fun g hg => b.2 g (h _ hg)⟩⟩
  conn := C.conn
def coreFiniteRoot {C : Complex 2 K F D B T} (c : Core C) (h : ∀ δ, T' δ ⊆ T δ) : Core (finiteRoot C h) where
  core := c.core
  up := c.up
  toFunInvFun := c.toFunInvFun
  height := c.height
  side := c.side
  full := c.full
  marks u hu hg := by
    obtain ⟨x, d, m⟩ := c.marks u hu hg
    exact ⟨x, d, fun g hg => m.1 g (h _ hg), m.2⟩
theorem algebraMapIdentity_26 (C : Complex 2 K F D B T) (k : K) (h : ∀ δ, algebraMap K F k ∈ T δ) (x : C.V) :
    (C.S x).finsuppStrictBound (algebraMap K F k) = (C.S C.root).finsuppStrictBound (algebraMap K F k) := by
  induction C.conn x with
  | refl => rfl
  | @tail y z _ s ih =>
    obtain ⟨d, d', s⟩ := s
    obtain ⟨len, -, b⟩ := (C.edge _ _ s).2
    have b1Impl : logLeNatAbs ((C.S z).w d' (algebraMap K F k)) = logLeNatAbs ((C.S y).w d (algebraMap K F k)) -
      len * primrecSucc ((C.S y).w d (algebraMap K F k)) := (b _ (h _)).2.1
    rw [(C.S y).const, Int.cast_zero, mul_zero, sub_zero, (C.S y).size, (C.S z).size] at b1Impl
    rw [← ih]
    rcases eq_or_ne (algebraMap K F k) 0 with e | e
    · simp [e]
    · have c1 := (C.S z).finsuppStrictBound.ne_zero_iff.2 e
      have c3Impl := (C.S y).finsuppStrictBound.ne_zero_iff.2 e
      exact le_antisymm ((multiplicativeIff c1 c3Impl).2 (Or.inr ⟨b1Impl, by rw [(C.S y).hPrimrecSuccEqZero, (C.S z).hPrimrecSuccEqZero]⟩))
        ((multiplicativeIff c3Impl c1).2 (Or.inr ⟨b1Impl.symm, by rw [(C.S y).hPrimrecSuccEqZero, (C.S z).hPrimrecSuccEqZero]⟩))
def TotalDegreeCondition (D : Derivation K F F) (b : Fin 4 → F) (k : K) (w : Valuation F Γ) : Prop :=
  (∀ i j, w (coordinateWronskian D b i j) ≤ w (algebraMap K F k * b 3 ^ 2)) ∧ ∃ i j, w (algebraMap K F k * b 3 ^ 2) ≤ w (coordinateWronskian D b i j)
variable {b : Fin 4 → F} {k : K} {w w' : Valuation F Γ}
theorem TotalDegreeCondition.isomorphicImpl_2 (h : TotalDegreeCondition D b k w) (e : w'.IsEquiv w) : TotalDegreeCondition D b k w' :=
  ⟨fun i j => (e _ _).2 (h.1 i j), h.2.imp fun _ z => z.imp fun _ z => (e _ _).2 z⟩
theorem TotalDegreeCondition.maxWronskianRatio (h : TotalDegreeCondition D b k w) (h0 : b 3 ≠ 0) (h3 : w (b 3) = maxCoordinateValuation w b) : maxWronskianRatio D w b = w (algebraMap K F k) := by
  obtain ⟨h1, i, j, h2⟩ := h
  rw [FourTermSeventhPowers.maxWronskianRatio, ← h3, div_eq_iff (pow_ne_zero 2 (w.ne_zero_iff.2 h0)), ← map_pow, ← map_mul]
  exact le_antisymm (Finset.sup_le fun q _ => h1 q.1 q.2) (h2.trans
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (i, j))))
theorem TotalDegreeCondition.evalIffFilter (h : TotalDegreeCondition D b k w) (s : FourTermEighthPowers.SubMatrixRelEqCases D b) : k ≠ 0 := by
  rintro rfl
  exact s.atTopAlgebraMap 0 1 (by decide) (by simpa using h.1 0 1)
theorem existsExistsMaxScale (S : DualNumberInProof 2 K F D) (h0 : b 3 ≠ 0) : ∃ k, TotalDegreeCondition D b k S.finsuppStrictBound := by
  obtain ⟨⟨i, j⟩, h⟩ := Finite.exists_max fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D b q.1 q.2)
  obtain ⟨k, hk⟩ := S.scale (coordinateWronskian D b i j / b 3 ^ 2)
  rw [map_div₀, div_eq_iff (S.finsuppStrictBound.ne_zero_iff.2 (pow_ne_zero 2 h0)), ← map_mul] at hk
  exact ⟨k, fun i' j' => (h (i', j')).trans hk.le, i, j, hk.ge⟩
theorem powBoundInProof_53 (h0 : b 3 ≠ 0) (h3 : w (b 3) = maxCoordinateValuation w b) (i j : Fin 4) : w (coordinateWronskian D b i j / b 3 ^ 2) ≤ maxWronskianRatio D w b := by
  rw [map_div₀, map_pow, h3, FourTermSeventhPowers.maxWronskianRatio, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (i, j))) le_rfl
end

variable {K F : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  {D : Derivation K F F}
theorem powIdentity_557 (p1 : binaryPolynomialBinaryPolynomial_4.colIdentityMemValuationSubring) (p2 : binaryPolynomialBinaryPolynomial_4.BinaryPolynomialImpl) (S : DualNumberInProof 2 K F D) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (hPowIdentity_39 : ζ ^ 8 = -1) (hs : FourTermEighthPowers.SubMatrixRelEqCases D a) (hd : Nonempty S.Dir) (hO : ∀ d, FourTermEighthPowers.PostCarrier D (S.w d) (S.δ d) a ζ X)
    {w : Valuation F Γ} (hw : w ∈ valuationInProof K (a 1 / a 3)) (he : S.finsuppStrictBound.IsEquiv w) :
    S.finsuppStrictBound (a 3) = maxCoordinateValuation S.finsuppStrictBound a ∧ maxWronskianRatio D S.finsuppStrictBound a ^ 2 = X := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have up : ∀ d i, S.w d (a i) = maxCoordinateValuation (S.w d) a → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := fun d i h => by
    obtain ⟨k, hk⟩ := existsExistsMemEqSupUniv S.finsuppStrictBound a
    exact le_antisymm (leSupMemUnivLe_2 _ _ _) (hk ▸ lamLeB S d (h ▸ leSupMemUnivLe_2 _ _ _))
  have hValuePos_12 : ∀ m, S.finsuppStrictBound (a m) ≠ maxCoordinateValuation S.finsuppStrictBound a → ∀ d i, i ≠ m → S.w d (a i) = maxCoordinateValuation (S.w d) a := fun m h d i hi => by
    have := maxIdentity_51 hPowIdentity_39 (p1 K F D _ _ a _ X (oneStrictBound_2 S d normBoundInProof_5) hPowIdentity_39 hs (hO d)).1 i m hi
    rcases max_choice (S.w d (a i)) (S.w d (a m)) with b | b
    · exact b.symm.trans this
    · exact (h (up d m (b.symm.trans this))).elim
  have t1 : S.finsuppStrictBound (a 1) = S.finsuppStrictBound (a 3) := by
    have := he.eq_one_iff_eq_one.2 (oneIdentity_91 hw)
    rwa [map_div₀, div_eq_one_iff_eq (S.finsuppStrictBound.ne_zero_iff.2 (hs.ne 3))] at this
  have h3 : S.finsuppStrictBound (a 3) = maxCoordinateValuation S.finsuppStrictBound a := by_contra fun h => h (t1.symm.trans (up hd.some 1 (hValuePos_12 3 h _ 1 (by decide))))
  have all : ∀ m, S.finsuppStrictBound (a m) = maxCoordinateValuation S.finsuppStrictBound a := fun m => by_contra fun h => by
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3) fun d => by
      rw [map_div₀, hValuePos_12 m h d 1 (fun z => h (z ▸ t1.trans h3)), ← hValuePos_12 m h d 3 (fun z => h (z ▸ h3)),
        div_self ((S.w d).ne_zero_iff.2 (hs.ne 3))]
    have := hw.2 (Polynomial.X - Polynomial.C c)
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
    refine (he.lt_one_iff_lt_one.1 hc).not_ge ?_
    rw [this]
    refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
    simp
  obtain ⟨e, heImpl⟩ := valuationCondition_19 K F D S ((finiteIUnionToFinite (D := D) a).toFinset.erase 0) (Finset.notMem_erase _ _) hd
  have cmp : ∀ g ∈ FourTermEighthPowers.algebraMapIdentity D a, S.w e g = S.finsuppStrictBound g := fun g hg => by
    rcases eq_or_ne g 0 with rfl | g0Impl
    · simp
    · exact eqOrNeNeZeroIffEq S e (heImpl g (Finset.mem_erase.2 ⟨g0Impl, (Set.Finite.mem_toFinset _).2 hg⟩))
  have c1 : ∀ i, S.w e (a i) = S.finsuppStrictBound (a i) := fun i => cmp _ ⟨i, i, Or.inl rfl⟩
  have c3Impl : maxCoordinateValuation (S.w e) a = maxCoordinateValuation S.finsuppStrictBound a := by simp only [maxCoordinateValuation, c1]
  have ofNatCond : ∀ i j, S.w e (coordinateWronskian D a i j) = S.finsuppStrictBound (coordinateWronskian D a i j) := fun i j => cmp _ ⟨i, j, Or.inr (Or.inr (Or.inr rfl))⟩
  have b := (p2 K F D _ _ a _ X (oneStrictBound_2 S e normBoundInProof_5) hPowIdentity_39 hs (hO e) fun i => by rw [c1, c3Impl, all]).2.1
  simp only [maxWronskianRatio, c3Impl, ofNatCond] at b ⊢
  exact ⟨h3, b⟩
omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem indepConditionGt {V : Type} [Finite V] (S : V → DualNumberInProof 2 K F D) {b : Fin 4 → F} {l : K} (W : FourTermEighthPowers.FrameGenusCondition) (hf : PairSpaceCondition D)
    (hc : IsCurveFunctionField K F) (s : FourTermEighthPowers.SubMatrixRelEqCases D b) (analyticAtInProof : l ≠ 0) (hN : ∀ x, InfDetFinDimData K (S x).finsuppStrictBound)
    (evalEqFderiv : ∀ w ∈ valuationInProof K (b 1 / b 3), ∃ x, (S x).finsuppStrictBound.IsEquiv w)
    (h : ∀ x, (∃ w ∈ valuationInProof K (b 1 / b 3), (S x).finsuppStrictBound.IsEquiv w) → (S x).finsuppStrictBound (b 3) = maxCoordinateValuation (S x).finsuppStrictBound b ∧
      (∀ i j, (S x).finsuppStrictBound (coordinateWronskian D b i j / b 3 ^ 2) ≤ (S x).finsuppStrictBound (algebraMap K F l)) ∧
      (S x).finsuppStrictBound (coordinateWronskian D b 2 0 / (b 3 ^ 2 * algebraMap K F l) - b 0 / b 3 * (b 2 / b 3)) < 1) :
    IndepCondition D (fun j => b j / b 3) l := by
  have le : ∀ g, (∀ x, (∃ w ∈ valuationInProof K (b 1 / b 3), (S x).finsuppStrictBound.IsEquiv w) → (S x).finsuppStrictBound g ≤ 1) → Le K (b 1 / b 3) g 1 :=
    fun g z => by simpa using hcInProof_2 S (c := 1) hN evalEqFderiv fun x hx => by simpa using z x hx
  refine ⟨hf, hc, divNeZeroDivPowGt s, powBoundOneBound_5 hf W (divNeZeroDivPowGt s), div_self (s.ne 3), analyticAtInProof,
    fun i j => ⟨le _ fun x hx => ?_, le _ fun x hx => ?_⟩, scaleIsEmptyOrNonempty S hN evalEqFderiv fun x hx => ?_⟩
  · rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((S x).finsuppStrictBound.ne_zero_iff.2 (s.ne 3))), (h x hx).1]
    exact leSupMemUnivLe_2 _ _ _
  · rw [natDegreeEqEval, powIdentity_229 b (s.ne 3), map_div₀,
      div_le_one₀ (zero_lt_iff.2 ((S x).finsuppStrictBound.ne_zero_iff.2 ((map_ne_zero _).2 analyticAtInProof)))]
    exact (h x hx).2.1 j i
  · rw [natDegreeEqEval, powIdentity_229 b (s.ne 3), div_div]
    exact (h x hx).2.2

theorem interCondition_2 (p1 : binaryPolynomialBinaryPolynomial_4.colIdentityMemValuationSubring) (p2 : binaryPolynomialBinaryPolynomial_4.BinaryPolynomialImpl) (sf : binaryPolynomialBinaryPolynomial_4.NormedFieldIsUltrametricDist_2) (subringInProof_8 : binaryPolynomialBinaryPolynomial_4.NormedFieldIsUltrametricDist) (caImpl : binaryPolynomialBinaryPolynomial_4.SupportMonomialCondition)
    (efImpl : binaryPolynomialBinaryPolynomial_4.NormedFieldDerivationCondition_2) (zMod_11 : binaryPolynomialBinaryPolynomial_4.NormedFieldDerivationCondition) : InterCondition := by
  intro hR pderivInProof_11 hAnalyticAtLeMax W hP hboundInProof K F _ _ _ _ _ _ D a ζ h2 hζ hf hc hW hs
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have hPowIdentity_39 : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → Fin 4 → F, b = fun i => FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a := ⟨_, rfl⟩
  have constantCoeffEqAdd : ∀ i, FourTermEighthPowers.SubMatrixRelEqCases D (b i) := fun i => hb ▸ finCasesInProof_4 hPowIdentity_39 (D.map_algebraMap ζ) hs i
  have b0Impl : b 0 = a := by rw [hb]; rfl
  have ms := powBoundOneBound_5 hf W hs
  have hk : ∀ i, ∃ k, ∃ w ∈ valuationInProof K (b i 1 / b i 3), TotalDegreeCondition D (b i) k w := fun i => by
    obtain ⟨C, ⟨c⟩, h1, -⟩ := hW {1, b i 1 / b i 3} (fun _ => {b i 1 / b i 3}) (Set.toFinite _) fun _ => Set.toFinite _
    obtain ⟨x, hx⟩ := elimInProof_16.existsValuationCondition_2 C c (fun x => (h1 x).2) (Or.inl rfl) (Or.inr rfl) (fun _ => rfl) fun z => by
      rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul] at z
      exact (constantCoeffEqAdd i).atTopAlgebraMap 3 1 (by decide)
        ((mul_eq_zero.1 z).resolve_left (pow_ne_zero 2 (inv_ne_zero ((constantCoeffEqAdd i).ne 3))))
    obtain ⟨k, hk⟩ := existsExistsMaxScale (C.S x) ((constantCoeffEqAdd i).ne 3)
    exact ⟨k, _, hx, hk⟩
  choose k w hw hz using hk
  obtain ⟨E, submoduleZMod, hE⟩ : ∃ E : Set F, E.Finite ∧ ∀ i j l, algebraMapMvPolynomial_3 D (b i) (k i) j l ∈ E ∧ b i j / b i l ∈ E ∧
      la D a j l / algebraMap K F (k 0) ∈ E ∧ algebraMap K F (k i) ∈ E :=
    ⟨_, Set.finite_iUnion fun q : Fin 3 × Fin 4 × Fin 4 => Set.toFinite ({algebraMapMvPolynomial_3 D (b q.1) (k q.1) q.2.1 q.2.2,
      b q.1 q.2.1 / b q.1 q.2.2, la D a q.2.1 q.2.2 / algebraMap K F (k 0), algebraMap K F (k q.1)} : Set F),
      fun i j l => ⟨Set.mem_iUnion.2 ⟨(i, j, l), Or.inl rfl⟩, Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inl rfl)⟩,
        Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inr (Or.inl rfl))⟩,
        Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inr (Or.inr rfl))⟩⟩⟩
  obtain ⟨C, ⟨c⟩, h1, h3, h4⟩ := hW (FourTermEighthPowers.algebraMapIdentity D a ∪ Set.range fun q : Fin 3 × Fin 4 => b q.1 q.2)
    (fun δ => FourTermEighthPowers.algebraMapIff D δ a (algebraMap K F ζ) ∪ E) ((finiteIUnionToFinite a).union (Set.finite_range _))
    fun _ => (univImage_27 _ _).union submoduleZMod
  haveI := C.finite
  have hN := fun x => (h1 x).2
  have evalEqFderiv := fun i => h3 (b i 1) (Or.inr ⟨(i, 1), rfl⟩) (b i 3) (Or.inr ⟨(i, 3), rfl⟩)
  have hd : ∀ x, Nonempty (C.S x).Dir := fun x => ⟨c.up x⟩
  have ce := fun i => algebraMapIdentity_26 C (k i) fun _ => Or.inr (hE i 0 0).2.2.2
  have hAlgebraMapIffNorm : ∀ x {y : K}, ‖y‖ < 1 → (C.S x).finsuppStrictBound (algebraMap K F y) < 1 := fun x y h =>
    lt_of_not_ge fun z => h.not_ge (by simpa using (hN x 1 y).1 (by simpa using z))
  have triImpl : ∀ {x y z : K}, ‖x - y‖ < 1 → ‖y - z‖ < 1 → ‖x - z‖ < 1 := fun h h' => by
    have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h h')
    rwa [sub_add_sub_cancel] at this
  have sub : ∀ δ, FourTermEighthPowers.algebraMapIff D δ a (algebraMap K F ζ) ⊆ FourTermEighthPowers.algebraMapIff D δ a (algebraMap K F ζ) ∪ E :=
    fun _ => Set.subset_union_left
  obtain ⟨X, -, hO | ⟨i, L, hF⟩⟩ := hP K F D a ζ _ (finiteRoot C sub) hζ hs ms Set.subset_union_left (coreFiniteRoot c sub)
  · replace hO : ∀ x d, FourTermEighthPowers.PostCarrier D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F ζ) X := hO
    have comapIffValuation := evalEqFderiv 0
    have hw0 := hw 0
    have hz0Impl := hz 0
    have hE0 := fun j l => (hE 0 j l).2.1
    rw [b0Impl] at comapIffValuation hw0 hz0Impl hE0
    obtain ⟨y, hy⟩ := comapIffValuation _ hw0
    have hX : ∀ x, (C.S x).finsuppStrictBound (algebraMap K F (k 0)) ^ 2 = X := fun x => by
      obtain ⟨g1, g2⟩ := powIdentity_557 p1 p2 (C.S y) hPowIdentity_39 hs (hd y) (hO y) hw0 hy
      rw [ce, ← ce 0 y, ← (hz0Impl.isomorphicImpl_2 hy).maxWronskianRatio (hs.ne 3) g1, g2]
    have mv : ∀ {polynomialMvPolynomial padicValNatInProof : Fin 4 → K} {v : Valuation F Γ}, (∀ y : K, ‖y‖ < 1 → v (algebraMap K F y) < 1) →
        AlgebraMapMvPolynomialCondition D a (k 0) polynomialMvPolynomial v → (∀ i, ‖polynomialMvPolynomial i - padicValNatInProof i‖ < 1) → AlgebraMapMvPolynomialCondition D a (k 0) padicValNatInProof v := fun hvImpl h r i j hi hj => by
      convert Valuation.map_sub_lt _ (Valuation.map_add_lt _ (h i j hi hj) (hvImpl _ (r j))) (hvImpl _ (r i)) using 2
      simp only [map_sub]; ring
    obtain ⟨⟨polynomialMvPolynomial, t3Impl, t0, tendstoGtCoeff⟩, intermediateFieldAdjoin_53⟩ := caImpl K F D _ _ C {polynomialMvPolynomial : Fin 4 → K // polynomialMvPolynomial 3 = 0 ∧ polynomialMvPolynomial 0 = polynomialMvPolynomial 1 + polynomialMvPolynomial 2 ∧ ∀ i, ‖polynomialMvPolynomial i‖ ≤ 1}
      (fun x θ => AlgebraMapMvPolynomialCondition D a (k 0) θ.1 (C.S x).finsuppStrictBound ∧ ∀ d, AlgebraMapMvPolynomialCondition D a (k 0) θ.1 ((C.S x).w d))
      (fun e θ => AlgebraMapMvPolynomialCondition D a (k 0) θ.1 ((C.S e.1).w e.2)) (fun θ θ' => ∀ i, ‖θ.1 i - θ'.1 i‖ < 1)
      ⟨fun _ _ => by simp, fun h i => by rw [norm_sub_rev]; exact h i, fun h h' i => triImpl (h i) (h' i)⟩
      (fun x _ _ h r => ⟨mv (fun _ => hAlgebraMapIffNorm x) h.1 r, fun d => mv (fun _ z => oneStrictBound_2 _ d (hAlgebraMapIffNorm x z)) (h.2 d) r⟩)
      (fun x => by
        obtain ⟨polynomialMvPolynomial, a1, a2, a3, a4Impl, ackBound_2⟩ := mvPolynomialHaveI p1 p2 K F D (C.S x) a ζ X (k 0) h2 hζ hs ms (hN x) (hd x) (hO x) (hX x)
        exact ⟨⟨polynomialMvPolynomial, a1, a2, a3⟩, ⟨a4Impl, ackBound_2⟩, ackBound_2⟩)
      fun e e' θ θ' he s s' => zMod_11 K F D _ _ C a (k 0) θ.1 θ'.1 e e' hs.ne h4 hN (fun _ i j => Or.inr (hE 0 i j).2.2.1)
        (fun _ i j => Or.inr (hE0 i j)) θ.2.2.2 θ'.2.2.2 θ.2.1 θ'.2.1 θ.2.2.1 θ'.2.2.1 (fun q hq => maxIdentity_51 hPowIdentity_39
          (p1 K F D _ _ a _ X (oneStrictBound_2 _ e'.2 normBoundInProof_5) hPowIdentity_39 hs (hO e'.1 e'.2)).1 q.1 q.2 hq) he s s'
    have go := fun x => mvPolynomialHaveI_2 p1 p2 valuationCondition_19 K F D (C.S x) a ζ X (k 0) polynomialMvPolynomial h2 hζ hs ms (hN x) (hd x) (hO x) (hX x)
      t3Impl t0 tendstoGtCoeff (intermediateFieldAdjoin_53 x).1 (intermediateFieldAdjoin_53 x).2
    obtain ⟨v, hvImpl⟩ := IsAlgClosed.exists_pow_nat_eq (polynomialMvPolynomial 2 / polynomialMvPolynomial 1) (by norm_num : 0 < 8)
    obtain ⟨g1, -, -, -, g2⟩ := go y ⟨_, hw0, hy⟩
    obtain ⟨v1, v2, -⟩ := g2 v hvImpl
    refine ⟨0, k 0 * polynomialMvPolynomial 1, indepConditionGt C.S W hf hc hs (mul_ne_zero (hz0Impl.evalIffFilter hs) fun z => by simp [z] at g1) hN comapIffValuation
      fun x hx => ⟨(go x hx).2.1 3, (go x hx).2.2.1, (go x hx).2.2.2.1⟩, Or.inl ⟨v, v1, v2, ?_, ?_⟩⟩ <;> rw [v1]
    · exact scaleIsEmptyOrNonempty C.S hN comapIffValuation fun x hx => ((go x hx).2.2.2.2 v hvImpl).2.2.1
    · exact scaleIsEmptyOrNonempty C.S hN comapIffValuation fun x hx => ((go x hx).2.2.2.2 v hvImpl).2.2.2
  · have signIdentity := subringInProof_8 K F D a ζ _ (finiteRoot C sub) X L i h2 hζ hf hc hs ms Set.subset_union_left (coreFiniteRoot c sub) hN hR pderivInProof_11 hAnalyticAtLeMax
      hF (hboundInProof K F D a ζ _ (finiteRoot C sub) hζ hs ms Set.subset_union_left (coreFiniteRoot c sub) X i L hF)
    have e : FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a = b i := by rw [hb]
    rw [e] at hF signIdentity
    replace hF : ∀ x, FourTermEighthPowers.Flat (C.S x) (b i) X ∧ FourTermEighthPowers.EtaleCoordinatesCondition_4 (C.S x) (b i) L := hF
    have s := constantCoeffEqAdd i
    have q3Impl := fun x => (C.S x).finsuppStrictBound.ne_zero_iff.2 (s.ne 3)
    have subInProof_11 : ∀ x, (∃ w ∈ valuationInProof K (b i 1 / b i 3), (C.S x).finsuppStrictBound.IsEquiv w) →
        (∀ j, (C.S x).finsuppStrictBound (b i j) = maxCoordinateValuation (C.S x).finsuppStrictBound (b i)) ∧ maxWronskianRatio D (C.S x).finsuppStrictBound (b i) = L ∧
        (C.S x).finsuppStrictBound (b i 2 / b i 3 - 1) < 1 ∧ (C.S x).finsuppStrictBound (b i 0 / b i 3 - b i 1 / b i 3) < 1 := by
      rintro x ⟨w, hw, he⟩
      have t1 := he.eq_one_iff_eq_one.2 (oneIdentity_91 hw)
      rw [map_div₀, div_eq_one_iff_eq (q3Impl x)] at t1
      obtain ⟨σ, hσ, -⟩ := (hF x).1.2.2.1.1
      obtain ⟨g1, g2⟩ := powStrictBound_21 _ D _ s.ne s.eq t1 σ hσ
      have continuousLinearMapInProof := (hF x).2.1
      rw [FourTermEighthPowers.inlIdentityInr, smallerPairValuationRatio, g1 0, g1 1, g1 2, g1 3, max_self, min_self, div_self (g1 3 ▸ q3Impl x), div_one] at continuousLinearMapInProof
      exact ⟨g1, continuousLinearMapInProof, subStrictBound_6 _ normBoundInProof_5 s.ne s.eq g1 g2⟩
    obtain ⟨y, hy⟩ := evalEqFderiv i _ (hw i)
    have hL : ∀ x, (C.S x).finsuppStrictBound (algebraMap K F (k i)) = L := fun x => by
      obtain ⟨g1, g2, -⟩ := subInProof_11 y ⟨_, hw i, hy⟩
      rw [ce, ← ce i y, ← ((hz i).isomorphicImpl_2 hy).maxWronskianRatio (s.ne 3) (g1 3), g2]
    obtain ⟨⟨m, m1⟩, hm⟩ := caImpl K F D _ _ C {m : K // ‖m‖ = 1} (fun x θ => MaxMvPolynomialCondition D (b i) (k i) θ.1 (C.S x).finsuppStrictBound)
      (fun e θ => MaxMvPolynomialCondition D (b i) (k i) θ.1 ((C.S e.1).w e.2)) (fun θ θ' => ‖θ.1 - θ'.1‖ < 1)
      ⟨fun _ => by simp, fun h => by rwa [norm_sub_rev], triImpl⟩
      (fun x _ _ h r j l a1 a2 a3 a4Impl => by
        convert Valuation.map_add_lt _ (h j l a1 a2 a3 a4Impl) (hAlgebraMapIffNorm x r) using 2
        rw [map_sub]; ring)
      (fun x => by
        obtain ⟨m, a1, a2, a3⟩ := sf K F D (C.S x) (b i) X L (k i) s (hN x) (hd x) (hF x).1 (hF x).2 (hL x)
        exact ⟨⟨m, a1⟩, a2, a3⟩)
      fun e e' θ θ' he s1 s2 => efImpl K F D _ _ C (b i) (k i) θ.1 θ'.1 e e' s.ne h4 hN (fun _ j l => Or.inr (hE i j l).1)
        (fun _ j l => Or.inr (hE i j l).2.1) θ.2.le θ'.2.le he s1 s2
    have m0 : m ≠ 0 := fun z => by simp [z] at m1
    have mvPolynomialInProof := (hz i).evalIffFilter s
    refine ⟨i, k i * m, ?_⟩
    rw [e]
    refine ⟨indepConditionGt C.S W hf hc s (mul_ne_zero mvPolynomialInProof m0) hN (evalEqFderiv i) fun x hx => ?_,
      Or.inr ⟨⟨scaleIsEmptyOrNonempty C.S hN (evalEqFderiv i) fun x hx => (subInProof_11 x hx).2.2.1,
        scaleIsEmptyOrNonempty C.S hN (evalEqFderiv i) fun x hx => (subInProof_11 x hx).2.2.2⟩, signIdentity⟩⟩
    obtain ⟨g1, g2, -⟩ := subInProof_11 x hx
    have w1Impl : (C.S x).finsuppStrictBound (algebraMap K F m) = 1 := le_antisymm (by simpa using (hN x m 1).2 (by simp [m1]))
      (by simpa using (hN x 1 m).2 (by simp [m1]))
    have one : ∀ j, (C.S x).finsuppStrictBound (b i j / b i 3) = 1 := fun j => by rw [map_div₀, g1 j, ← g1 3, div_self (q3Impl x)]
    refine ⟨g1 3, fun j l => ?_, ?_⟩
    · rw [map_mul, map_mul, w1Impl, mul_one, hL, ← g2]; exact powBoundInProof_53 (s.ne 3) (g1 3) j l
    · have continuousLinearMapInProof := hm x 0 2 (Or.inl rfl) (Or.inl rfl) (by rw [g1 0, g1 1, max_self]) (by rw [g1 2, g1 3, max_self])
      have := s.ne 0; have := s.ne 2; have := s.ne 3
      have := (map_ne_zero (algebraMap K F)).2 mvPolynomialInProof; have := (map_ne_zero (algebraMap K F)).2 m0
      rw [show coordinateWronskian D (b i) 2 0 / (b i 3 ^ 2 * algebraMap K F (k i * m)) - b i 0 / b i 3 * (b i 2 / b i 3) =
        (algebraMapMvPolynomial_3 D (b i) (k i) 0 2 - algebraMap K F m) * (b i 0 / b i 3) * (b i 2 / b i 3) / algebraMap K F m by
          rw [algebraMapMvPolynomial_3, map_mul]; field_simp, map_div₀, map_mul, map_mul, one, one, w1Impl, mul_one, mul_one, div_one]
      exact continuousLinearMapInProof

end Arithmetic.TwoAdicEighthPowers
