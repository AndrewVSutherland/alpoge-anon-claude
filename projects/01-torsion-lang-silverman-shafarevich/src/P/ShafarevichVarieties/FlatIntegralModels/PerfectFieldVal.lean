import P.ShafarevichVarieties.NonIsotrivialFamilies.DerivationOver

noncomputable section

open MvPolynomial NumberField IsDedekindDomain IsLocalRing SmoothHypersurfaces

namespace ProjectiveVarieties

section Defs
variable {s N n a : ℕ} {A L : Type} [CommRing A] [Field L]

def Flat (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) : Prop := ∀ (u : A) f, u ≠ 0 → C u * f ∈ I → f ∈ I

def IsUnitIdealCondition [IsLocalRing A] (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) : Prop := ∀ l : Fin N → A, (∃ i, IsUnit (l i)) →
  ∃ Q P : Ideal (AddSubmonoidSubmoduleCarrier N A), Q.IsPrime ∧ P.IsPrime ∧ I ≤ Q ∧ Q ≤ P ∧ (∀ u, C u ∈ Q → u = 0) ∧
    (maximalIdeal A).map C ≤ P ∧ ∑ i, C (l i) * X i ∉ P ∧ ∀ f ∈ P, ∃ h ∉ P, h * f ∈ I ⊔ (maximalIdeal A).map C

def SubringMulVecCondition (e e' : ℕ) (I I' : Ideal (AddSubmonoidSubmoduleCarrier N A)) (γ γ' : singleIdentityLeD N n a A) (ι : A →+* L) (g : Matrix (Fin N) (Fin N) L)
    (c₀ : L) : Prop := ∀ (k : Type) [Field k] (φ : L →+* k) (x) (w : Fin (n + 1) → Fin N → k), subringInProof_3 I (φ.comp ι) x →
  OrthonormalCondition I (φ.comp ι) x w → subringInProof_3 I' (φ.comp ι) ((g.map φ).mulVec x) ∧
    OrthonormalCondition I' (φ.comp ι) ((g.map φ).mulVec x) (fun i => (g.map φ).mulVec (w i)) ∧ ∀ c, Val e γ (φ.comp ι) x w c →
      Val e' γ' (φ.comp ι) ((g.map φ).mulVec x) (fun i => (g.map φ).mulVec (w i)) (φ c₀ * c)

def SubgroupCondition (O : ValuationSubring L) (F : LieSubmoduleSubmoduleCondition_2 s N L) : Prop := (∀ α, F.coeff α ∈ O) ∧ ∃ α, O.valuation (F.coeff α) = 1

def SubgroupConditionComapCondition (n d a b : ℕ) (O : ValuationSubring L) (F : LieSubmoduleSubmoduleCondition_2 s N L) : Prop :=
  SubgroupCondition O F ∧ IdealMvPolynomialCutMoveData n d a b ((colLeSpan d F).comap (map O.subtype))

def SubgroupConditionIdealCondition (n d a b : ℕ) (O : ValuationSubring L) (F : LieSubmoduleSubmoduleCondition_2 s N L) : Prop := SubgroupCondition O F ∧ ∃ I : Ideal (AddSubmonoidSubmoduleCarrier N O),
  inrBound (I.map (map O.subtype)) = colLeSpan d F ∧ IsUnitIdealCondition I ∧ ∃ e γ, IsHomogeneousEvalCondition n a b e I γ

def valuationPrimes (F : LieSubmoduleSubmoduleCondition_2 s N L) : Prop := ∀ (K : Type) [Field K] [Algebra L K] (O : ValuationSubring K)
  [PerfectField (ResidueField O)] (g : GL (Fin N) K), Over L O →
    aevalInProof g.val (map (algebraMap L K) F) = map (algebraMap L K) F → ∀ i j, g.val i j ∈ O

end Defs

def MatrixValCondition_2 : Prop := ∀ (N n a e : ℕ) (A k : Type) [CommRing A] [Field k] (γ : singleIdentityLeD N n a A) (φ : A →+* k) (x : Fin N → k)
  (w : Fin (n + 1) → Fin N → k), (∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) c,
    Val e γ φ x (fun i => ∑ j, M i j • w j) c ↔ Val e γ φ x w (c * M.det ^ a)) ∧
  (x ≠ 0 → LinearIndependent k w → ∀ c c', Val e γ φ x w c → Val e γ φ x w c' → c = c') ∧
  ∀ b I, IsHomogeneousEvalCondition n a b e I γ → (∀ c t, Val e γ φ x w c → Val e γ φ (t • x) (fun i => t • w i) (t ^ b * c)) ∧
    (subringInProof_3 I φ x → OrthonormalCondition I φ x w → ∃ c, c ≠ 0 ∧ Val e γ φ x w c)

def IsDomainIsLocalRingCondition : Prop := ∀ (N n d a b : ℕ) (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] (I : Ideal (AddSubmonoidSubmoduleCarrier N A)),
  IdealMvPolynomialCutMoveData n d a b I → Flat I → IsUnitIdealCondition I

def IsDomainIsLocalRingCondition_2 : Prop := ∀ (N c : ℕ) (A J : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [Fintype J]
  (G : J → AddSubmonoidSubmoduleCarrier N A), SubringGenCondition_2 c G → IndexMatrixCondition (gen G) → IsUnitIdealCondition (gen G)

def IntermediateFieldAdjoinCondition_3 : Prop := ∀ (N : ℕ) (k E : Type) [Field k] [Field E] [Algebra k E] (x w : Fin N → E),
  IntermediateField.adjoin k (Set.range x) = ⊤ → (∀ f : AddSubmonoidSubmoduleCarrier N k, aeval x f = 0 → ∑ i, aeval x (pderiv i f) * w i = 0) →
    ∃ D : Derivation k E E, ∀ i, D (x i) = w i

def PerfectFieldIdealCondition : Prop := ∀ (N n : ℕ) (k E : Type) [Field k] [PerfectField k] [Field E] [Algebra k E] (P : Ideal (AddSubmonoidSubmoduleCarrier N k))
  (x : Fin N → E) (D : Fin (n + 1) → Derivation k E E), P.IsPrime → (∀ (K : Type) [Field K] (φ : k →+* K) y,
    subringInProof_3 P φ y → ∃ w : Fin (n + 1) → Fin N → K, OrthonormalCondition P φ y w) → (∀ f ∈ P, aeval x f = 0) →
  LinearIndependent E (fun i j => D i (x j)) → ∀ f, aeval x f = 0 → f ∈ P

def IdealIsHomogeneousCondition : Prop := ∀ (N n d a b : ℕ) (L ι : Type) [Field L] [Fintype ι] (I : Ideal (AddSubmonoidSubmoduleCarrier N L)) (u v : ι → AddSubmonoidSubmoduleCarrier N L)
  (r : ℕ), IdealMvPolynomialCutMoveData n d a b I → (∀ i, (u i).IsHomogeneous r ∧ (v i).IsHomogeneous r) →
  (∀ i j, u i * v j - u j * v i ∈ I) →
  (∀ (k : Type) [Field k] (φ : L →+* k) x, subringInProof_3 I φ x → ∃ i, eval₂ φ x (v i) ≠ 0) → ∃ c : L, ∀ i, u i - C c * v i ∈ I

def IdealInrBoundCondition_2 : Prop := ∀ (N n d a b e e' : ℕ) (A L : Type) [CommRing A] [Field L] (ι : A →+* L) (I I' : Ideal (AddSubmonoidSubmoduleCarrier N A))
  (γ γ' : singleIdentityLeD N n a A) (g : GL (Fin N) L), IsHomogeneousEvalCondition n a b e I γ → IsHomogeneousEvalCondition n a b e' I' γ' →
  IdealMvPolynomialCutMoveData n d a b (inrBound (I.map (map ι))) → inrBound (I.map (map ι)) = move g (inrBound (I'.map (map ι))) →
    ∃ c₀, SubringMulVecCondition e e' I I' γ γ' ι g.val c₀

def ValuationSubringIdealCondition_6 : Prop := ∀ (N n a b e : ℕ) (A F : Type) [CommRing A] [Field F] (O : ValuationSubring F) (f : A →+* O)
  (I : Ideal (AddSubmonoidSubmoduleCarrier N A)) (γ : singleIdentityLeD N n a A) (x : Fin N → O), IsHomogeneousEvalCondition n a b e I γ → (∃ i, IsUnit (x i)) →
  (∀ g ∈ I, eval₂ f x g = 0) → ∃ (w : Fin (n + 1) → Fin N → O) (c : Oˣ), Val e γ f x w c.val ∧
    OrthonormalCondition I (O.subtype.comp f) (fun i => x i) (fun i j => w i j) ∧
    OrthonormalCondition I ((residue O).comp f) (fun i => residue O (x i)) (fun i j => residue O (w i j)) ∧
    ∀ v : Fin N → O, (fun i => (v i : F)) ∈ tangent I (O.subtype.comp f) (fun i => x i) →
      ∃ m : Fin (n + 1) → O, v = ∑ i, m i • w i

def ValuationSubringPerfectField_2 : Prop := ∀ (N n d a b e e' : ℕ) (L : Type) [Field L] (O : ValuationSubring L)
  [PerfectField (ResidueField O)] (I I' : Ideal (AddSubmonoidSubmoduleCarrier N O)) (γ γ' : singleIdentityLeD N n a O) (g : Matrix (Fin N) (Fin N) O) (c₀ : L),
  IsHomogeneousEvalCondition n a b e I γ → IsHomogeneousEvalCondition n a b e' I' γ' → IsUnitIdealCondition I → (∃ i j, IsUnit (g i j)) →
  SubringMulVecCondition e e' I I' γ γ' O.subtype (g.map O.subtype) c₀ →
    1 ≤ O.valuation c₀ ∧ (0 < a → O.valuation c₀ = 1 → IdealMvPolynomialCutMoveData n d a b I' → IsUnit g.det)

def SubmoduleLiftCondition : Prop := ∀ (N n d a b e : ℕ) (L : Type) [Field L] (O : ValuationSubring L) [PerfectField (ResidueField O)]
  (I I' : Ideal (AddSubmonoidSubmoduleCarrier N O)) (γ : singleIdentityLeD N n a O) (g : GL (Fin N) L), 0 < a → IsHomogeneousEvalCondition n a b e I γ → IsUnitIdealCondition I →
  IdealMvPolynomialCutMoveData n d a b I' → Flat I' → inrBound (I.map (map O.subtype)) = move g (inrBound (I'.map (map O.subtype))) →
    ∃ t : Lˣ, ∀ i j, (t : L) * g.val i j ∈ O ∧ (t : L)⁻¹ * (g⁻¹).val i j ∈ O

def ValuationSubringIdealCondition_2 : Prop := ∀ (N : ℕ) (K L : Type) [Field K] [Field L] [Algebra K L] (O : ValuationSubring K)
  (O' : ValuationSubring L) (f : O →+* O') (I : Ideal (AddSubmonoidSubmoduleCarrier N K)), (∀ x : O, (f x : L) = algebraMap K L x) →
    (I.comap (map O.subtype)).map (map O.subtype) = I ∧
    (I.map (map (algebraMap K L))).comap (map O'.subtype) = (I.comap (map O.subtype)).map (map f)

def ValuationSubringSubgroupCondition : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (F : LieSubmoduleSubmoduleCondition_2 s N K), SupportElimInrCondition d F →
  (F ≠ 0 → (∃ u : Kˣ, SubgroupCondition O (C (u : K) * F)) ∧ (IdealMvPolynomialCutMoveData n d a b (colLeSpan d F) → SubgroupConditionComapCondition n d a b ⊤ F)) ∧
  (∀ (u : Kˣ) (g : GL (Fin N) K), colLeSpan d (C (u : K) * aevalInProof g.val F) = move g (colLeSpan d F)) ∧
  (SubgroupConditionComapCondition n d a b O F → SubgroupConditionIdealCondition n d a b O F ∧ (∀ (u : K) (g : GL (Fin N) K), O.valuation u = 1 →
      (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) → SubgroupConditionComapCondition n d a b O (C u * aevalInProof g.val F)) ∧
    ∀ (L : Type) [Field L] [Algebra K L] (O' : ValuationSubring L), O'.comap (algebraMap K L) = O →
      SubgroupConditionComapCondition n d a b O' (map (algebraMap K L) F))

def ValuationSubringPerfectField : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] (O : ValuationSubring L) [PerfectField (ResidueField O)]
  (F : LieSubmoduleSubmoduleCondition_2 s N L) (u : Lˣ) (g : GL (Fin N) L), 0 < a → 0 < d → SupportElimInrCondition d F → SubgroupConditionComapCondition n d a b O F →
  SubgroupConditionIdealCondition n d a b O (C (u : L) * aevalInProof g.val F) → SubgroupConditionComapCondition n d a b O (C (u : L) * aevalInProof g.val F) ∧
    (u = 1 → ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O)

def IsAlgClosedMatrixCondition_2 : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (F : LieSubmoduleSubmoduleCondition_2 s N k)
  (Y : Matrix (Fin N) (Fin N) k), (q : k) ≠ 0 → SupportElimInrCondition d F → valuationPrimes F → IsNilpotent Y → instMulActionInProof Y F = 0 → Y = 0

def IsAlgClosedValuationPrimesCondition : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (F : LieSubmoduleSubmoduleCondition_2 s N k) (y : Fin N → k),
  (q : k) ≠ 0 → SupportElimInrCondition d F → valuationPrimes F → instMulActionInProof (Matrix.diagonal y) F = 0 → y = 0

def IsAlgClosedMatrixCondition : Prop := ∀ (s N d : ℕ) (k : Type) [Field k] [IsAlgClosed k] (F : LieSubmoduleSubmoduleCondition_2 s N k) (Y : Matrix (Fin N) (Fin N) k),
  SupportElimInrCondition d F → instMulActionInProof Y F = 0 → ∃ (g : GL (Fin N) k) (y : Fin N → k) (Z : Matrix (Fin N) (Fin N) k), IsNilpotent Z ∧
    Y = g.val * (Matrix.diagonal y + Z) * (g⁻¹).val ∧ instMulActionInProof (Matrix.diagonal y) (aevalInProof g.val F) = 0 ∧
      instMulActionInProof Z (aevalInProof g.val F) = 0

def Stab : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (n a b : ℕ) (k : Type) [Field k] (F : LieSubmoduleSubmoduleCondition_2 s N k), (q : k) ≠ 0 → 0 < a →
  0 < d → SupportElimInrCondition d F → F ≠ 0 → IdealMvPolynomialCutMoveData n d a b (colLeSpan d F) → ∃ I, (matrixInProof_85 I F).det ≠ 0

def CharZeroValuationSubringCondition_14 : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (O : ValuationSubring L) (F : LieSubmoduleSubmoduleCondition_2 s N O),
  ArithmeticActionMvPolynomial n d a b (map O.subtype F) → SubgroupCondition O (map O.subtype F) → ∀ f : AddSubmonoidSubmoduleCarrier N O,
    f ∈ Submodule.span O (Set.range (valueEqZero_11 d F)) ↔ map O.subtype f ∈ colLeSpan d (map O.subtype F) ∧ f.IsHomogeneous d

def CharZeroValuationSubringCondition_16 : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (n a b : ℕ) (L : Type) [Field L] [CharZero L]
  (O : ValuationSubring L) (F : LieSubmoduleSubmoduleCondition_2 s N L), 0 < a → O.valuation (q : L) = 1 → ArithmeticActionMvPolynomial n d a b F → SubgroupConditionComapCondition n d a b O F →
    MvPolynomialSubtypeCondition (N - (n + 1)) d O F

def CharZeroIdealCondition_3 : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (AddSubmonoidSubmoduleCarrier N K)), 0 < a →
  IdealMvPolynomialCutMoveData n d a b I → MvPolynomialIsHomogeneousCondition_13 I →
    I = ⊥ ∨ ∃ s < (finsuppAntidiagUniv N d).card, ∃ F : LieSubmoduleSubmoduleCondition_2 s N K, ArithmeticActionMvPolynomial n d a b F ∧ colLeSpan d F = I

def NumberFieldFinrankCondition_108 : Prop := ∀ s N d r : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : LieSubmoduleSubmoduleCondition_2 s N L) (g : GL (Fin N) L)
  (H : ℝ), Module.finrank ℚ L ≤ r → 1 ≤ H → SupportElimInrCondition d F → (∃ I, (matrixInProof_85 I F).det ≠ 0) →
  (∀ α, CardNatAbsCondition H (F.coeff α) ∧ CardNatAbsCondition H ((aevalInProof g.val F).coeff α)) → ∀ i j, CardNatAbsCondition (c * H ^ c) (g.val i j)

def lamInProof : Prop := ∀ s N n d a b r : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : LieSubmoduleSubmoduleCondition_2 s N L) (H : ℝ),
  Module.finrank ℚ L ≤ r → 1 ≤ H → ArithmeticActionMvPolynomial n d a b F → (∀ α, DerivationMvPolynomialCondition H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
    (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, O.valuation (D : L) = 1 → SubgroupConditionIdealCondition n d a b O F

def AddSubmonoidCoeffCondition : Prop := (∀ (L : Type) [Field L] [NumberField L] (O : ValuationSubring L), PerfectField (ResidueField O)) ∧
  ∀ s N d : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : LieSubmoduleSubmoduleCondition_2 s N L) (H : ℝ), SupportElimInrCondition d F → 1 ≤ H →
    (∀ (g : Matrix (Fin N) (Fin N) L), (∀ α, DerivationMvPolynomialCondition H (F.coeff α)) → (∀ i j, DerivationMvPolynomialCondition H (g i j)) →
      ∀ α, DerivationMvPolynomialCondition (c * H ^ c) ((aevalInProof g F).coeff α)) ∧
    (0 < d → (∀ α, CardNatAbsCondition H (F.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c * H ^ c ∧
      ∀ α, DerivationMvPolynomialCondition (c * H ^ c) ((C ((t : L) ^ ((s + 1) * d)) * F).coeff α))

def NumberFieldFinrankCondition_208 (a b : ℕ) : Prop := ∀ s N n d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (M : ℕ) (F : LieSubmoduleSubmoduleCondition_2 s N K), 0 < M → ArithmeticActionMvPolynomial n d a b F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → MvPolynomialSubtypeCondition (N - (n + 1)) d O F) → NumberFieldFinrankCondition_81 c M F

def NumberFieldFinrankCondition_6 (a b : ℕ) : Prop := ∀ s N n d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (M : ℕ) (F : LieSubmoduleSubmoduleCondition_2 s N K), 0 < M → ArithmeticActionMvPolynomial n d a b F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → SubgroupConditionComapCondition n d a b O F) →
      ∃ g : GL (Fin N) K, ∀ α, DerivationMvPolynomialCondition (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c) ((aevalInProof g.val F).coeff α)

def NumberFieldFinrankCondition_13 : Prop := ∀ s N n d a b r : ℕ, 0 < a → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (F : LieSubmoduleSubmoduleCondition_2 s N K), ArithmeticActionMvPolynomial n d a b F →
    IdealMvPolynomialCutMoveData n d a b (colLeSpan d F) → (∀ v ∉ S, GoodReductionImpl n d a b (v.valuation K).valuationSubring (colLeSpan d F)) →
      ∃ (u : Kˣ) (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧ ∀ O : ValuationSubring K,
        O.valuation ((t * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : K) = 1 → SubgroupConditionComapCondition n d a b O (C (u : K) * aevalInProof g.val F)

end ProjectiveVarieties
