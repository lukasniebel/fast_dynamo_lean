/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Local.SeedParameters
public import FastDynamo.Local.ModifiedBessel
public import FastDynamo.Local.ModifiedBesselIRecurrence
public import FastDynamo.Local.ModifiedBesselK
public import FastDynamo.Local.ModifiedBesselKAnalytic
public import FastDynamo.Local.ModifiedBesselKRecurrence
public import FastDynamo.Global.ScaleSelection
public import FastDynamo.Global.BackgroundMultiplierScalarAlgebra
public import FastDynamo.Fourier.AxialL2
public import FastDynamo.Fourier.PeriodicH2
public import FastDynamo.Fourier.PeriodicH2AxialSector
public import FastDynamo.Fourier.ProductH2
public import FastDynamo.Analysis.PeriodicWeakDerivative
public import FastDynamo.Analysis.PeriodicWeakDerivativeTest
public import FastDynamo.Analysis.Holder
public import FastDynamo.Analysis.TransverseVecMultipliers
public import FastDynamo.Analysis.TransverseVecMultiplierAlgebra
public import FastDynamo.Analysis.TransverseWeightedDiffusion
public import FastDynamo.Analysis.TorusHaarTransport
public import FastDynamo.Analysis.ProductFourier
public import FastDynamo.Analysis.ProductWeakDerivative
public import FastDynamo.Analysis.ProductScalarEnergy
public import FastDynamo.Analysis.ProductVectorCalculus
public import FastDynamo.Analysis.ProductDivergenceEnergy
public import FastDynamo.Analysis.WeakLeibniz
public import FastDynamo.Analysis.WeakLeibnizAxial
public import FastDynamo.Analysis.WeakLeibnizVelocity
public import FastDynamo.Analysis.TransverseWeightedLeibniz
public import FastDynamo.Analysis.TransverseChainRule
public import FastDynamo.Analysis.TransverseVecCutoffMultiplier
public import FastDynamo.Analysis.ProductTransportEnergy
public import FastDynamo.Analysis.ProductVectorH1
public import FastDynamo.Analysis.InductionDivergence
public import FastDynamo.Analysis.TransverseW1Inf
public import FastDynamo.Analysis.TransverseChart
public import FastDynamo.Analysis.LiouvilleFormula
public import FastDynamo.Analysis.R3Assembly
public import FastDynamo.Analysis.R3BlockComplexify
public import FastDynamo.Analysis.Realification
public import FastDynamo.Analysis.WholePlaneFourier
public import FastDynamo.Analysis.ScalarSecondPartial
public import FastDynamo.Analysis.ScalarSecondPartialBridges
public import FastDynamo.Analysis.WholePlaneH2
public import FastDynamo.Analysis.WholePlaneSobolev
public import FastDynamo.Analysis.WholePlaneH1Core
public import FastDynamo.Analysis.WholePlaneIntegralWeakDerivative
public import FastDynamo.Analysis.WholePlaneUnitCircleSurface
public import FastDynamo.Analysis.WholePlaneRadialExponential
public import FastDynamo.Analysis.WholePlanePiecewiseSliceIBP
public import FastDynamo.Analysis.WholePlaneUnitCircleSlices
public import FastDynamo.Analysis.WholePlaneSliceProductRule
public import FastDynamo.Analysis.WholePlaneTwoJumpIntegrationByParts
public import FastDynamo.Analysis.WholePlaneUnitDiskSliceGeometry
public import FastDynamo.Analysis.WholePlaneUnitCircleWeightedSlices
public import FastDynamo.Analysis.WholePlaneUnitDiskFibreDerivativeSource
public import FastDynamo.Analysis.WholePlaneUnitDiskFibreBranches
public import FastDynamo.Analysis.AntiDual
public import FastDynamo.Analysis.WholePlaneH1AntiDual
public import FastDynamo.Analysis.ComplexForm
public import FastDynamo.Analysis.AnalyticOperatorHelpers
public import FastDynamo.Analysis.WholePlaneScaling
public import FastDynamo.Analysis.WholePlaneCoefficientScaling
public import FastDynamo.Analysis.WholePlaneCoefficientScalingCoordinateCompatibility
public import FastDynamo.Analysis.WholePlaneLInfTempered
public import FastDynamo.Analysis.WholePlaneScalarLeibniz
public import FastDynamo.Analysis.WholePlaneCoordinateDistributions
public import FastDynamo.Analysis.BoundedOperatorMultiplier
public import FastDynamo.Analysis.WholePlaneBesselWeight
public import FastDynamo.Analysis.FourierMultiplierSub
public import FastDynamo.Analysis.WholePlaneCoordinateH1
public import FastDynamo.Analysis.WholePlaneH1L4Embedding
public import FastDynamo.Analysis.WholePlaneL4FormPerturbationHolder
public import FastDynamo.Analysis.WholePlaneLocalCompactness
public import FastDynamo.Analysis.WholePlaneBandLimitedCompactness
public import FastDynamo.Analysis.WholePlaneBandLimitedRellich
public import FastDynamo.Analysis.WholePlaneBandLimitedRellichUnconditional
public import FastDynamo.Analysis.WholePlaneLocalCompactnessUnconditional
public import FastDynamo.Operator.WholePlanePivotAntiDual
public import FastDynamo.Operator.FixedSector
public import FastDynamo.Operator.WholePlaneLocal
public import FastDynamo.Local.RadialVelocity
public import FastDynamo.Local.PonomarenkoDispersionAnalytic
public import FastDynamo.Local.ModifiedBesselWronskian
public import FastDynamo.Local.ModifiedBesselIIntegral
public import FastDynamo.Local.ModifiedBesselKGaussian
public import FastDynamo.Local.ModifiedBesselIGaussian
public import FastDynamo.Local.ModifiedBesselGaussianMoments
public import FastDynamo.Local.PonomarenkoOrderOneProduct
public import FastDynamo.Local.PonomarenkoGaussianFactors
public import FastDynamo.Local.PonomarenkoRadialJump
public import FastDynamo.Local.ModifiedBesselKODE
public import FastDynamo.Local.ModifiedBesselBoundaryBehavior
public import FastDynamo.Local.PonomarenkoFreeOmegaInterface
public import FastDynamo.Local.PonomarenkoRealRadialBridge
public import FastDynamo.Local.PonomarenkoRadialODE
public import FastDynamo.Local.PonomarenkoOriginProfiles
public import FastDynamo.Local.ComplexRadius
public import FastDynamo.Local.PonomarenkoCartesianInteriorDerivative
public import FastDynamo.Local.PonomarenkoCartesianExteriorDerivative
public import FastDynamo.Local.PonomarenkoCartesianExteriorPhysicalDerivative
public import FastDynamo.Local.PonomarenkoCartesianExteriorDecay
public import FastDynamo.Local.WholePlaneSliceRadius
public import FastDynamo.Local.PonomarenkoExteriorDerivativeDecay
public import FastDynamo.Local.PonomarenkoExteriorSecondDerivative
public import FastDynamo.Local.PolarHessianCalculus
public import FastDynamo.Local.PonomarenkoExteriorSecondPartialBounds
public import FastDynamo.Local.PonomarenkoCartesianPolarLaplacian
public import FastDynamo.Local.ParameterizedRadialSmoothing
public import FastDynamo.Operator.AssociatedForm
public import FastDynamo.Operator.ComplexFormAntiDual
public import FastDynamo.Operator.ScalarCoefficientPivot
public import FastDynamo.Operator.CompactAdjoint
public import FastDynamo.Operator.CompactOperatorSum
public import FastDynamo.Operator.FormCoercivityConstants
public import FastDynamo.Operator.Contour
public import FastDynamo.Operator.Riesz
public import FastDynamo.Operator.RieszDomainCalculus
public import FastDynamo.Operator.RieszResolventIdentity
public import FastDynamo.Operator.ResolventHolomorphy
public import FastDynamo.Operator.ResolventPropagation
public import FastDynamo.Operator.FixedSectorBasic
public import FastDynamo.Operator.PointwiseResolvent
public import FastDynamo.Operator.RieszProjectionCalculus
public import FastDynamo.Operator.FredholmIsolation
public import FastDynamo.Operator.AnalyticFredholm
public import FastDynamo.Operator.DomainPencilFredholm
public import FastDynamo.Operator.Product
public import FastDynamo.Operator.Compatibility
public import FastDynamo.Operator.CurlFormHMinus1
public import FastDynamo.Operator.Evolution
public import FastDynamo.Operator.RealCompatibility
public import FastDynamo.Finish.NegativeDiffusivity
public import FastDynamo.Finish.RealSolution
public import FastDynamo.Reduction.ExactScalingParameters
public import FastDynamo.Reduction.ExactScalingC2
public import FastDynamo.Operator.FiniteDimensionalDeterminant
public import FastDynamo.Analysis.L2SetRestriction
public import FastDynamo.Analysis.TransverseLocalizedNorm
public import FastDynamo.Operator.FixedSectorResolvent
public import FastDynamo.Local.HelicalProfile
public import FastDynamo.Global.CellGeometry
public import FastDynamo.Local.ParameterizedHelicalProfile
public import FastDynamo.Operator.FixedSectorDiffusionInverse
public import FastDynamo.Operator.FixedSectorLowerOrderDecay
public import FastDynamo.Operator.HorizontalProjection
public import FastDynamo.Operator.HorizontalSector
public import FastDynamo.Operator.VerticalZeroExtend
public import FastDynamo.Operator.WholePlaneLocalC2
public import FastDynamo.Global.TorusCellPlacement
public import FastDynamo.Global.TorusChartEmbedding
public import FastDynamo.Global.TorusChartL2Operators
public import FastDynamo.Global.TorusIocFundamentalBox
public import FastDynamo.Global.TorusChartH2Transfer
public import FastDynamo.Operator.CompactAtkinson
public import FastDynamo.Operator.CompactAtkinsonIndexZero
public import FastDynamo.Operator.ResolventAnnulus
public import FastDynamo.Operator.AnalyticFredholmContinuation
public import FastDynamo.Global.TorusHelicalSource
public import FastDynamo.Global.TorusChartWeakTransfer
public import FastDynamo.Global.ConstantCoefficientWeakForm
public import FastDynamo.Global.TorusChartFourierWeakTransfer
public import FastDynamo.Analysis.BumpAffineScaling
public import FastDynamo.Global.WholePlaneW1InfCertificates
public import FastDynamo.Global.TransverseCoefficientMultipliers
public import FastDynamo.Global.TorusLocalCoreMeasurability
public import FastDynamo.Analysis.WholePlaneScalarH2Leibniz
public import FastDynamo.Global.TorusVelocityConcrete
public import FastDynamo.Global.MatchingCellScalingParameters
public import FastDynamo.Global.TorusAxialVelocityChartFields
public import FastDynamo.Global.TorusAxialVelocityConcrete
public import FastDynamo.Global.TorusAxialPlateauRadial
public import FastDynamo.Global.TorusFullVelocityConcrete
public import FastDynamo.Global.FrequencyRatioDichotomy
public import FastDynamo.Global.DomainOperatorNumericalRange
public import FastDynamo.Operator.DomainOperatorClosedRangeAdjoint
public import FastDynamo.Global.ReducedInductionEnergyIdentity
public import FastDynamo.Global.ReducedInductionAdjoint
public import FastDynamo.Global.ReducedInductionHalfPlaneResolvent
public import FastDynamo.Global.ParametrixExplicitCutoffDerivatives
public import FastDynamo.Global.ParametrixNeumannCorrection
public import FastDynamo.Global.LocalizedSummandAlgebra
public import FastDynamo.Global.PeriodicSecondOrderCutoffs
public import FastDynamo.Analysis.TransverseSmoothH2CutoffMultiplier
public import FastDynamo.Analysis.TransverseSmoothBumpH2CutoffConcrete
public import FastDynamo.Analysis.TransverseSmoothBumpPeriodization
public import FastDynamo.Global.CorrectedRieszProjectionEigenmode
public import FastDynamo.Global.ConstantCoefficientBackgroundResolvent
public import FastDynamo.Global.WholePlaneEllipticRegularity
public import FastDynamo.Operator.RieszSpectralMomentCalculus
public import FastDynamo.Operator.RieszEigenvalueLocalization
public import FastDynamo.Operator.AdjointRealizationFromResolvent
public import FastDynamo.Analysis.ProductH2DenseEmbedding
public import FastDynamo.Analysis.WholePlaneH2DenseEmbedding
public import FastDynamo.Global.CorrectedRieszProjectionSpectralCalculus
public import FastDynamo.Global.TorusSupportedH2Output
public import FastDynamo.Local.ModifiedBesselHigherGaussianMoments
public import FastDynamo.Local.ModifiedBesselKSecondOrderGaussian
public import FastDynamo.Local.PonomarenkoSecondOrderProduct
public import FastDynamo.Local.PonomarenkoSectorOrderOneProduct
public import FastDynamo.Local.ModifiedBesselProductExpansion
public import FastDynamo.Local.PonomarenkoSegmentDispersion
public import FastDynamo.Local.PonomarenkoSegmentRoot
public import FastDynamo.Local.WholePlaneC2
public import FastDynamo.Local.HorizontalWeakForm
public import FastDynamo.Local.HorizontalFreeForm
public import FastDynamo.Local.HorizontalFormOperator
public import FastDynamo.Local.HorizontalFormCompactness
public import FastDynamo.Local.HorizontalModeBranches
public import FastDynamo.Local.HorizontalModeH1
public import FastDynamo.Local.HorizontalModeWeakIdentity
public import FastDynamo.Local.HorizontalModeSurface
public import FastDynamo.Local.HorizontalModeSecondDerivatives
public import FastDynamo.Local.HorizontalModeExteriorSecondDerivatives
public import FastDynamo.Local.HorizontalModeBulkIdentity
public import FastDynamo.Local.HorizontalModeBulkL2
public import FastDynamo.Local.HorizontalModeInterface
public import FastDynamo.Local.HorizontalModeEigenpair
public import FastDynamo.Local.HorizontalModeIsolation
public import FastDynamo.Local.HorizontalFormResolvent
public import FastDynamo.Local.HorizontalModeContour
public import FastDynamo.Local.HorizontalFormDelta
public import FastDynamo.Local.HorizontalSmoothedVelocity
public import FastDynamo.Local.HorizontalFormPerturbation
public import FastDynamo.Local.HorizontalFormSmallness
public import FastDynamo.Local.HorizontalFormNeumann
public import FastDynamo.Local.HorizontalDeltaResolvent
public import FastDynamo.Local.HorizontalRieszPerturbation
public import FastDynamo.Local.HorizontalFormStrongIdentification
public import FastDynamo.Local.HorizontalSeedResolventH2
public import FastDynamo.Local.HorizontalSeedWitness
public import FastDynamo.Local.HorizontalSeedUniformResolvent
public import FastDynamo.Finish.MagneticScale
public import FastDynamo.Finish.GrowingModeEvolution
public import FastDynamo.Dynamics.StronglyContinuousSemigroup
public import FastDynamo.Dynamics.StrongSolutionUniqueness
public import FastDynamo.Dynamics.GrowthBound
public import FastDynamo.Dynamics.SemigroupRestriction
public import FastDynamo.Dynamics.GrowthBoundLimit
public import FastDynamo.Dynamics.HilleYosida.OperatorExp
public import FastDynamo.Dynamics.HilleYosida.ResolventRay
public import FastDynamo.Dynamics.HilleYosida.YosidaApproximant
public import FastDynamo.Dynamics.HilleYosida.ApproximantSemigroup
public import FastDynamo.Dynamics.HilleYosida.Convergence
public import FastDynamo.Dynamics.HilleYosida.Semigroup
public import FastDynamo.Dynamics.HilleYosida.Invariance
public import FastDynamo.Dynamics.HilleYosida.Realization
public import FastDynamo.Dynamics.HilleYosida.Generation
public import FastDynamo.Dynamics.Assembly.AxialHilbertSum
public import FastDynamo.Dynamics.Assembly.AxialSectorDomain
public import FastDynamo.Dynamics.Assembly.UniformSectorResolvent
public import FastDynamo.Dynamics.Assembly.SolenoidalSubspace
public import FastDynamo.Dynamics.Assembly.ProductResolvent
public import FastDynamo.Dynamics.Assembly.ProductSemigroup
public import FastDynamo.Dynamics.Assembly.SemigroupOrbit
public import FastDynamo.Dynamics.Assembly.MainGrowthRate
public import FastDynamo.Dynamics.Assembly.MainGrowthRateLimit
public import FastDynamo.Dynamics.MainGrowthFloor
public import FastDynamo.Dynamics.Flow.LipschitzRate
public import FastDynamo.Dynamics.ParticleFlow
public import FastDynamo.Dynamics.Flow.RadialShear
public import FastDynamo.Dynamics.Flow.CellProfiles
public import FastDynamo.Dynamics.Flow.CauchyLipschitz
public import FastDynamo.Dynamics.Flow.CellFlowMap
public import FastDynamo.Dynamics.Flow.PlaneFlow
public import FastDynamo.Dynamics.Flow.PlaneFlowRegularity
public import FastDynamo.Dynamics.Flow.PlaneFlowLipschitz
public import FastDynamo.Dynamics.Flow.PeriodizedFlowData
public import FastDynamo.Dynamics.Flow.PeriodizedFlowSymbol
public import FastDynamo.Dynamics.Flow.AreaFormula
public import FastDynamo.Dynamics.Flow.TorusFlow
public import FastDynamo.Dynamics.Flow.Trajectory
public import FastDynamo.Dynamics.Flow.Entropy
public import FastDynamo.Dynamics.Flow.FlowDerivative
public import FastDynamo.Dynamics.Flow.Liouville
public import FastDynamo.Dynamics.Flow.MeasurePreserving
public import FastDynamo.Dynamics.Flow.ParticleFlowProof
public import FastDynamo.Dynamics.Flow.ParticleFlowUniqueness
public import FastDynamo.Dynamics.Ideal.CauchyOperator
public import FastDynamo.Dynamics.Ideal.GradientOrthogonality
public import FastDynamo.Dynamics.Ideal.SolenoidalInvariance
public import FastDynamo.Dynamics.Ideal.FlowComposition
public import FastDynamo.Dynamics.Ideal.StrongContinuity
public import FastDynamo.Dynamics.Ideal.IdealGroup
public import FastDynamo.Dynamics.ReducedInductionHilleYosidaRay
public import FastDynamo.Global.WholePlaneAESupport
public import FastDynamo.Global.TorusCellSeedCoefficientBridge
public import FastDynamo.Global.TorusCellAxialPlateauBridge
public import FastDynamo.Global.TorusChartMultiplierDescent
public import FastDynamo.Global.WholePlaneCutoffCommutator
public import FastDynamo.Global.TorusGlobalVelocityQualitative
public import FastDynamo.Main
public import FastDynamo.Operator.CompactBaseFredholm
public import FastDynamo.Operator.DiagonalCompact
public import FastDynamo.Operator.HorizontalSectorCoercivity
public import FastDynamo.Operator.HorizontalSectorBasic
public import FastDynamo.Finish.AxialRecoveredField
public import FastDynamo.Finish.AxialRecovery
public import FastDynamo.Global.HorizontalTransportSkewness
public import FastDynamo.Global.TorusBackgroundWeightedEnergy
public import FastDynamo.Global.TorusBackgroundVelocity
public import FastDynamo.Global.TorusBackgroundMultiplier
public import FastDynamo.Global.TorusBackgroundParameters
public import FastDynamo.Global.TorusBackgroundResolvent
public import FastDynamo.Global.WholePlaneScaledLocalResolvent
public import FastDynamo.Global.SpectralCircleGrowthFloor
public import FastDynamo.Global.HorizontalSpectralExtraction
public import FastDynamo.Global.ParametrixCutoffs
public import FastDynamo.Global.HorizontalCutoffCommutator
public import FastDynamo.Global.TorusTwoSummandParametrix
public import FastDynamo.Global.TorusParametrixError
public import FastDynamo.Global.TorusSchwartzPeriodicCutoff
public import FastDynamo.Global.HorizontalCutoffMultiplier
public import FastDynamo.Global.TorusPlacedCutoffC2
public import FastDynamo.Global.TorusPlacedCutoffVelocity
public import FastDynamo.Global.TorusCellPlacedCutoffs
public import FastDynamo.Global.TorusBackgroundParametrixBridge
public import FastDynamo.Global.WholePlaneHorizontalFibre
public import FastDynamo.Global.TorusChartC2Transfer
public import FastDynamo.Global.TorusChartProjectionTransport
public import FastDynamo.Global.TorusChartActionBridge
public import FastDynamo.Global.TorusChartCutoffSupport
public import FastDynamo.Global.TorusChartC2AuxiliaryCutoff
public import FastDynamo.Global.TorusChartC2TransportedField
public import FastDynamo.Global.TorusChartC2TransportedBounds
public import FastDynamo.Global.TorusSelectedLocalResolventData
public import FastDynamo.Global.TorusSelectedCellParametrixData
public import FastDynamo.Global.TorusSelectedWitness
public import FastDynamo.Global.TorusSelectedContourIdentity
public import FastDynamo.Global.TorusGlobalRieszNonzero
public import FastDynamo.Global.TorusGlobalSpectralTransfer
public import FastDynamo.Operator.ReducedInductionScaling
public import FastDynamo.Global.TorusGlobalVelocityRegularity
public import FastDynamo.Global.PairChartRotation
public import FastDynamo.Global.TorusGlobalVelocityLipschitz
public import FastDynamo.Global.GlobalParameterChoice
public import FastDynamo.Local.LocalSeedC2
public import FastDynamo.Local.LocalSeedC2Concrete
public import FastDynamo.Global.TorusSelectedCellVelocityFacts
public import FastDynamo.Global.TorusSelectedCellChartAgreement
public import FastDynamo.Global.GlobalParameterChoiceConcrete
public import FastDynamo.Global.ParameterChainWitnesses
public import FastDynamo.Global.GlobalSpectralTransferConcrete
public import FastDynamo.Global.MainTheoremWitnesses
public import FastDynamo.MainTheorem
public import FastDynamo.Global.GlobalSpectralTransferAllCells
public import FastDynamo.Analysis.LiteralThreeTorus
public import FastDynamo.Analysis.TorusNet
public import FastDynamo.Analysis.TranslationByParts
public import FastDynamo.Analysis.EntropyCriterion
public import FastDynamo.Analysis.LiteralTorusRepresentative
public import FastDynamo.Analysis.LiteralThreeTorusGradient
public import FastDynamo.Analysis.LiteralL2Curve
public import FastDynamo.Analysis.LpCompMeasurePreserving
public import FastDynamo.Analysis.LogLinearGrowth
public import FastDynamo.Global.TransverseFundamentalBox
public import FastDynamo.MainTheoremStrengthened
public import FastDynamo.Dynamics.MainLagrangianClauses
public import FastDynamo.Dynamics.Assembly.FastDynamo
public import FastDynamo.Dynamics.Assembly.NormalizedGrowthRate
public import FastDynamo.Dynamics.EnergyIdentity
public import FastDynamo.Dynamics.NormalizedLagrangianClauses
public import FastDynamo.Dynamics.SemigroupTimeRescaling
public import FastDynamo.Finish.MagneticScaleMain
public import FastDynamo.Finish.RealPartNotEigenmode
public import FastDynamo.Finish.ZeroMean
public import FastDynamo.Global.TorusBackgroundResolventHolomorphic
public import FastDynamo.Local.HorizontalSpectrumEigenvalue
public import FastDynamo.MainTheoremNormalized
public import FastDynamo.Operator.ResolventSetHolomorphy
public import FastDynamo.Dynamics.Assembly.ProductInductionEnergy
public import FastDynamo.Dynamics.Ideal.VelocityGradient
public import FastDynamo.Dynamics.IdealWeakForm
public import FastDynamo.Dynamics.IdealWeakFormRescaling
public import FastDynamo.Dynamics.SemigroupGenerator
public import FastDynamo.Global.TorusGlobalVelocityDerivativeBridge
public import FastDynamo.Global.LipschitzW1Inf
public import FastDynamo.Global.TorusGlobalVelocityGraph
public import FastDynamo.Operator.StrongHolomorphy
public import FastDynamo.Operator.UnboundedResolvent
public import FastDynamo.Analysis.LiteralTorusMollifier
public import FastDynamo.Dynamics.AnalyticSemigroup
public import FastDynamo.Dynamics.Assembly.InductionMeanConservation
public import FastDynamo.Dynamics.Assembly.SolenoidalGenerator
public import FastDynamo.Dynamics.Flow.VariationalEquation
public import FastDynamo.Dynamics.HilleYosida.GeneratorIdentification
public import FastDynamo.Operator.ProductH2Compact
public import FastDynamo.Dynamics.AnalyticSemigroupGenerator
public import FastDynamo.Dynamics.Assembly.NegativeSobolevResolvent
public import FastDynamo.Dynamics.Assembly.PhysicalInductionUniqueness
public import FastDynamo.Dynamics.Ideal.LipschitzTestFields
public import FastDynamo.Dynamics.Ideal.WeakSolution
public import FastDynamo.Analysis.LiteralFriedrichsCommutator
public import FastDynamo.Dynamics.SemigroupSpectralMapping
public import FastDynamo.Dynamics.SemigroupSpectrumHalfPlane
public import FastDynamo.Dynamics.HilleYosida.ResolventExponential
public import FastDynamo.Dynamics.HilleYosida.ExponentialLimit
public import FastDynamo.Dynamics.HilleYosida.SectorialOperator
public import FastDynamo.Dynamics.HilleYosida.SectorialGeneration
public import FastDynamo.Dynamics.HilleYosida.SectorialPerturbation
public import FastDynamo.Analysis.ProductW1Inf
public import FastDynamo.Analysis.InductionCurl
public import FastDynamo.Analysis.ProductH2Multiplier
public import FastDynamo.Dynamics.Assembly.SolenoidalLaplacian
public import FastDynamo.Dynamics.Assembly.InductionGeneration
public import FastDynamo.Dynamics.Assembly.InductionSpectralGrowth
public import FastDynamo.Dynamics.Assembly.InductionSemigroupSpectrum
public import FastDynamo.Dynamics.Ideal.CharacteristicIdentity
public import FastDynamo.Dynamics.Ideal.WeakSolutionUniqueness
public import FastDynamo.Dynamics.SemigroupResolvent
public import FastDynamo.Dynamics.TrotterKato
public import FastDynamo.Dynamics.VanishingDiffusivity.ProductBridge
public import FastDynamo.Dynamics.VanishingDiffusivity.IdealGenerator
public import FastDynamo.Dynamics.VanishingDiffusivity.Limit
public import FastDynamo.Dynamics.Assembly.SemigroupSpectralGrowth
public import FastDynamo.Challenge.Statement
public import FastDynamo.Challenge.FourierDictionary
public import FastDynamo.Challenge.Solenoidal
public import FastDynamo.Challenge.H2Dictionary
public import FastDynamo.Challenge.InductionSymbol
public import FastDynamo.Challenge.Velocity
public import FastDynamo.Challenge.Flow
public import FastDynamo.Challenge.SemigroupEigenmode
public import FastDynamo.Challenge.InductionSemigroup
public import FastDynamo.Challenge.Eigenmode
public import FastDynamo.Challenge.IdealSymbol
public import FastDynamo.Challenge.IdealGroup
public import FastDynamo.Challenge.IdealUniqueness
public import FastDynamo.Challenge.Main

/-!
# Fast dynamo: root module

This library formalises the paper *A fast dynamo with zero topological entropy*
(L. Niebel, arXiv:2608.02586v3): both halves of Theorem 1.2 (`thm:main`), the spectral one and
the dynamical one, together with the results around it — Lemma A.1
(`lem:semigroup-spectral-growth`), `prop:particle-flow`, `cor:ideal-growth` with the weak
form of the ideal induction equation, `cor:magnetic-scale` at the theorem's witnesses, and
the assertions of Remarks 1.4–1.7.  The release surface is:

* `FastDynamo.Main`: the statement `MainPhysicalConclusion` (the theorem's "More
  precisely" clause and its real-datum clause, without the semigroup growth-rate clause)
  and its reduction to the reduced-operator target `MainReducedTarget`.
* `FastDynamo.MainTheorem`: the proofs `mainPhysicalConclusion_holds`
  and `mainReducedTarget_holds`.
* `FastDynamo.MainTheoremStrengthened`: the stronger form the proof delivers,
  `main_theorem_strengthened` — explicit witnesses `mainVelocity`, `mainEps0`,
  `mainGrowthFloor` with `γ₀ = g_* ≥ (3/4)(448 − 4π²) ≥ 288`, Proposition 7.1 at
  every admissible cell, the normalised velocity, the qualitative regularity of the
  velocity's chart-side and periodised representatives, the magnetic clauses on the
  literal `Torus 3`, the growth-rate clause `γ(u, ε) ≥ γ₀` for `0 < ε ≤ ε₀`, and
  `eq:main-thm-growth` for the semigroup orbit of the real datum and for every solution of the
  curl-form equation with that datum, at the triple of the spectral clauses.
* `FastDynamo.MainTheoremNormalized`: every clause of Theorem 1.2 for the normalised velocity
  of Remark 1.6, `mainTheoremNormalized_holds`.
* `FastDynamo.Finish.MagneticScaleMain`: `cor:magnetic-scale` at the witnesses of the theorem,
  `main_theorem_magnetic_scale`.
* `FastDynamo.Dynamics.Assembly.FastDynamo`: the definitions of dynamo, fast dynamo and slow
  dynamo of §1.1, and `isFastDynamo_mainVelocity`.
* `FastDynamo.Dynamics.Assembly.InductionSpectralGrowth`: Lemma A.1 for every velocity
  `u ∈ W^{1,∞}(T³; ℝ³)`, `inductionSpectralGrowth_holds`.
* `FastDynamo.Dynamics.Assembly.SemigroupSpectralGrowth`: Lemma A.1 together with the facts of
  §1.1 on `γ(u, ε)`, for the axially independent velocities for which `gamma` is defined,
  `semigroupSpectralGrowth_holds`.
* `FastDynamo.Dynamics.MainLagrangianClauses`: the dynamical half at the same
  velocity — `mainTheoremDynamical_holds` for the theorem's own two clauses
  (its last sentence) and `mainTheoremLagrangian_holds` for the larger bundle
  `prop:particle-flow` + `cor:ideal-growth` it is projected from — hence Theorem 1.2
  in full, `mainTheoremComplete_holds`; the ideal solution group as the unique solution group
  of the ideal induction equation, `existsUnique_isIdealSolutionGroup_mainLiteralVelocity`;
  and the ideal–resistive gap `ideal_resistive_gap_holds` (the chain
  `γ_id(u) = 0 < γ₀ ≤ liminf_{ε ↓ 0} γ(u, ε)`, which joins the last clause of the theorem to
  `eq:main-growth-conclusion`; the paper states it as no single result).
* `FastDynamo.Dynamics.VanishingDiffusivity.Limit`: Remark 1.7,
  `tendstoUniformlyOn_resistiveEvolution_mainIdealGroup`.

**Citations.**  Throughout this library the paper is cited by its LaTeX labels
(`thm:main`, `lem:axial-recovery`, `eq:main-thm-growth`, …), by the theorem numbers of the
paper (Theorem 1.2, Proposition 7.1, …) and by its section numbers (§1–§8, Appendix A).  The
Lean identifiers say `transverse` where the paper says "horizontal"; the correspondence is
recorded in `FastDynamo/Conventions.lean`.

The proof is assembled from the following layers (see `docs/MODULE_MAP.md`):

* `Conventions`, `Fourier/*`, `Analysis/*`: the torus, Fourier-graph Sobolev
  spaces, weak derivatives and Leibniz rules, periodic multipliers and cut-offs,
  whole-plane Fourier analysis, `H²` regularity, Rellich compactness, and the literal
  three-torus with its gradient, the mollifier `J_δ` and the Friedrichs commutator.
* `Operator/*`: domain operators, resolvents, Riesz projections, Fredholm and
  compactness theory, the resolvent set and spectrum of a partially defined operator,
  holomorphy of resolvents, the compact embedding `H² ↪ L²` of the product torus, the reduced,
  auxiliary and physical induction operators, the horizontal two-component operator of
  `lem:torus-sector-basic`, and the whole-plane local operator.
* `Local/*`: the two-component local seed (`prop:local-seed`): modified Bessel functions,
  the Ponomarenko dispersion function and its certified root on a segment, the piecewise
  Cartesian mode of `lem:jump-horizontal-mode` and its regularity, the horizontal form
  operator with its resolvent, its spectrum in the right half-plane (isolated eigenvalues)
  and local Riesz projection, the smoothed helical velocity, and the seed record
  `LocalSeedC2`.
* `Reduction/*`: the scaling identity `eq:scaling` of `lem:exact-renormalization`.
* `Global/*`: scale families, cell placement, the global velocity and its regularity
  (including its derivative at every point), the parameter choice, the background resolvent
  of `prop:background-resolvent` and its holomorphy, and the rescaled local resolvents of
  `cor:scaled-local-resolvents`, the torus charts and cut-offs, the two-summand parametrix and
  its error (`lem:parametrix-error`), the contour resolvent and the non-zero Riesz projection,
  the spectral transfer (`prop:global-spectral-transfer`), and the witnesses of the main
  theorem.
* `Finish/*`: the recovery of the axial component (`lem:axial-recovery`), divergence-free
  complex eigenmodes, the real datum and its exact `L²` norm law, the strong-solution
  certificate, the magnetic-length bounds and `cor:magnetic-scale`, the zero mean of the
  constructed fields (Remark 1.5, `rem:scope-intro`), Remark 1.4 on the real part of the
  mode, and the negative-diffusivity counterexample.
* `Dynamics/*` (Eulerian): the semigroup interface, uniqueness of forward strong
  solutions, the a priori energy bound and the energy identity `eq:energy-competition`, the
  Hille–Yosida generation theorem built from scratch in dissipative form, the product
  induction semigroup and its solenoidal restriction, and the growth rate `γ(u, ε)` with its
  floor and ceiling `γ₀ ≤ γ(u, ε) ≤ ‖∇⊥ u‖_∞` at the explicit witnesses; the growth bound of a
  semigroup as a limit (`Dynamics/GrowthBoundLimit.lean`) and its time rescaling; the
  generator of a semigroup, analytic semigroups, compactness and spectral mapping, the
  generator `L_{ε,u}` of the semigroup on `L²_σ`, and `γ(u, ε)` as a limit and as the
  spectral bound — Lemma A.1 (`lem:semigroup-spectral-growth`), stated as one structure in
  `Dynamics/Assembly/SemigroupSpectralGrowth.lean`; the dynamo definitions of §1.1.
* `Dynamics/Assembly/{NegativeSobolevResolvent,PhysicalInductionUniqueness,SemigroupOrbit}.lean`:
  "its solution" of `eq:main-thm-growth` — every forward strong solution of the curl-form
  equation with datum in `L²_σ` is the semigroup orbit, and the real datum's orbit is the
  explicit real curve and obeys the exact growth law, at the triple of the spectral clauses
  `MainPhysicalClausesAt` (`MainSemigroupOrbitClauses`).
* `Dynamics/ParticleFlow.lean`: the statement layer of the dynamical half —
  `IsParticleFlow`, `HasZeroTopologicalEntropy`, `IsIdealInductionGroup`,
  `MainLagrangianClauses` and `MainTheoremDynamicalClauses`.
* `Dynamics/IdealWeakForm.lean`, `Dynamics/IdealWeakFormRescaling.lean`: the weak form of the
  ideal induction equation — `IsIdealTestField`, `IsIdealWeakSolution`,
  `IsIdealSolutionGroup` — and its behaviour under time rescaling.
* `Dynamics/Flow/*` (Lagrangian): the particle flow.  The plane
  rotation and the radial shear bounds, the cell profiles and the single-cell flow
  map, the accumulating plane flow and its `ℤ²`-periodisation, the Lipschitz
  constants, the descent to `Torus 3` (`literalFlow`), the power rule and
  the Lipschitz bound for the topological entropy; the existence and uniqueness of the particle
  flow of a Lipschitz velocity (`existsUnique_isParticleFlow_of_lipschitzWith`) and its
  identification with `literalFlow` by following a trajectory (`literalFlow_unique`,
  `isParticleFlow_literalFlow`); the derivative `DΦ_t` and its
  complexification, the variational equation `eq:flow-variational-equation`, Liouville's formula
  and `det DΦ_t = 1`, measure preservation by the area formula;
  `eq:explicit-particle-flow` at torus level with the fixed points and the centre
  speed, and, in `Flow/LipschitzRate.lean`, the optimal Lipschitz constant `lipConst`
  with `lim_{|t| → ∞} |t|⁻¹ log Lip(Φ_t) = 0` (`prop:particle-flow`).
* `Dynamics/Ideal/*`: the ideal induction group.  The Cauchy transport operator `𝒯₀(t)` on
  `L²(T³;ℂ³)` with its bound by the Lipschitz constant of the flow, the distributional divergence
  identity for Lipschitz test functions and the invariance of the solenoidal subspace, strong
  continuity from smooth fields by density, the corestricted group `idealGroup` with
  `isIdealInductionGroup_idealGroup`; the velocity gradient and the stretching operator,
  the Cauchy orbits as weak solutions, the extension of the weak identity to Lipschitz test
  fields, the characteristic identity for weak solutions, and the uniqueness of weak solutions
  and of the solution group.
* `Dynamics/MainLagrangianClauses.lean`: the assembly — `MainLagrangianClauses` and
  `MainTheoremDynamicalClauses` at the constructed velocity, `MainTheoremLagrangian`,
  `MainTheoremDynamical`, `MainTheoremComplete`, the unique solution group and the
  ideal–resistive gap; `Dynamics/NormalizedLagrangianClauses.lean` the same for the
  normalised velocity.
* `Dynamics/SemigroupResolvent.lean`, `Dynamics/TrotterKato.lean`: the resolvent of a generator
  as a Laplace transform and the first Trotter–Kato approximation theorem (Engel–Nagel III.4.8).
* `Dynamics/VanishingDiffusivity/*`: Remark 1.7 — the bridge between the product picture of
  the resistive semigroup and the literal picture of the ideal group, the core `H² ∩ L²_σ` of
  the generator of the ideal group by the Friedrichs commutator lemma, and the limit `ε ↓ 0` by
  the Trotter–Kato theorem.

* `Challenge/*`: Theorem 1.2 in the form of the Challenge statement (`Challenge.lean` at the
  root of the repository), which uses only mathlib notions and fourteen short definitions.
  `Challenge/Statement.lean` repeats those definitions character for character (namespace
  `FastDynamoChallenge`); the other modules identify them with the library's objects — Fourier
  coefficients, `L²_σ`, `H²`, the Fourier symbol of the induction operator, the induction
  semigroup, the particle flow, the ideal solution group — and `Challenge/Main.lean` proves the
  statement (`challenge_statement`).

`Check.lean` and `FastDynamo/AxiomAudit.lean` form the audited surface; the
release gate is `scripts/audit.sh`.
-/
