import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoResidualEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveProjectionVolume
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.RealFrameVolume
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveFullFrame
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerComplementVolume
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerTupleGaussianCost
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerTupleGaussianReference
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoResidualSplit
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoSplitOutputNoise
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianComplementFloor
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossProjection
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveFrameComplement
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerVolumeReindex
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianReferenceBounds
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.CanonicalComplement
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossInterferenceSplit
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.CanonicalPairEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossSplitLaw
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FlagReceiveFrames
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReverseHullFrameExistence
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCodeFiniteBounds
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoUserNoiseTranspose
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReverseHullEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCodeReceiverBound
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianEntropyFloor
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossCleanLaw
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoPhysicalInputProduct
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCodeLayeredEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossPhysical
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCodeDirectBound
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalNoiseLower
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossNoiseUsers
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCodeInformationBound
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UnconditionalPairEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalInputInformationBound
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossNoise
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentNoiseEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalInputInformation
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoFanoEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoOperationalEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoInterferenceEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalConditionalSmoothing
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoInterferenceMoment
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedInputInformation
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedInputReference
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedFlatBounds
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoIndependentShift
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothedLayerEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentShiftBlock
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothedLayerPast
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCrossPacked
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentShiftCanonical
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoDirectOperational
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedInputLayerChain
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCodeLayerSumBox
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentShiftEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCodeLayerBox
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalLayerEntropyBox
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoOutputEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoSmoothedEntropyUpper
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoOutputCleanLaw
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoCleanEnergy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalLayerBlockEnergy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalLayerEnergy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MutualReferenceEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoMessageSignal
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoOutputQuadratures
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularLayerEntropyUpper
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerLatentEnergy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedBlockEntropyUpper
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedBlockMarginalDensity
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.CodeInputEnergy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedMarginalDensity
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoObservationProduct
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockConditionalPowerUpper
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockConditionalEntropyUpper
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoMessageProduct
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalEnergy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularLayerEntropyLower
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockConditionalEntropyLower
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalVarianceEntropyLower
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoOperationalNoise
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoDirectInterferenceDPI
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.VarianceEntropyLower
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedEntropyLower
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockSmoothingEnergy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoDirectSplitDPI
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoDirectPostprocess
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.OperationalConverseCapacity
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockPowerEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalNoiseBlockSplit
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalNoiseSplit
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.OperationalConverseReduction
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConverseQuantitative
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianUniformBlockHalf
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockVolume
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConverseCodeNormalization
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianNoiseUniformDependent
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianNoiseHalfSplit
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockScaledEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EnvelopeHullFlag
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianNoiseUniformScale
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EnvelopeCompleteHull
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianNoiseBlockSplit
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EnvelopeVertexList
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianNoiseSmallScale
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EnvelopeGridVertices
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FiniteBreakpointOrder
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalScaledEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EnvelopeSlopeRuns
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ScaledGaussianEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EnvelopeBreakpoints
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianNoiseComplement
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianNoiseSplit
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayeredEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EnvelopeIntegerSegments
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReverseHullFrameSpanning
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCrossMarginal
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCrossLaw
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReverseHullCard
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FlagFrameSpanning
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerFrameReconstruction
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FlagFrames
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReverseHullFlag
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalTriangularShift
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalFlagGeometry
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalTriangular
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularCanonical
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalCanonicalEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerEntropyBridge
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularVariableWeights
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerPhysicalInput
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DependentGaussianEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularLayersComplete
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerPhysicalNoise
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerTimeGaussian
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularLayersSum
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerGaussianReindex
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DependentLayerPastBridge
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DependentLayerChainSteps
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularLayerAjn
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerFrameGaussianScale
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularLayer
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerFrameGaussian
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedLayerPast
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DependentLayerChain
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockAjnComplete
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockAjnMoments
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockAjnCosts
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiverBlockKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalShiftKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TimewiseLinear
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockAjn
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UsersSmoothedBlockKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UsersMapEquiv
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockAjnSum
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedBlockKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockFlatten
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockReceiver
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedBlockPast
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ShiftedAjnLayer
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UsersSmoothedOutputKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UsersSmoothedOutputBound
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalBlockChain
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalShiftBound
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UsersGaussianDomination
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UsersGaussianFlat
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalTranslation
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UsersAdditiveJoint
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnCoordinates
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnSmoothedLayer
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalAdditiveDomination
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalDominatedKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SurjectiveGaussianDensity
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnGeometry
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SurjectiveOrthonormal
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SurjectiveRows
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnReferenceLayer
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnConditionalBridge
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnUncentered
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnReferenceBridge
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianFactorDensity
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianLinearDensity
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianLinearMoment
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EntropyTranslation
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnLayer
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothedKLFinite
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReferenceDensity
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothedKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalLayer
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalReferenceEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothingScale
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothingVarianceMoment
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoFano
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothingVariance
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalReferenceKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothingAjn
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalUsers
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothingMoment
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothingDensity
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalSmoothing
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AchievableDoF
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.Achievability
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeDichotomy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeConfigurationRate
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeHighDigit
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeInterference
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeDigitWords
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeHighInput
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeRate
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.VectorDigitFamily
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeCross
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ScalarHausdorff
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.VectorDigitProduct
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeDigitSums
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ScalarPackingCover
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.VectorDigitLaw
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeFrames
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeInput
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ScalarMassSet
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ScalarDigitDimension
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.VertexRate
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FrameRate
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.VertexInterference
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UniformSignals
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PairInformation
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectedNoise
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SubspaceFrames
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EffectiveProjection
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DirectTransfer
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PairedSignals
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProductDimension
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveFrame
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectedRates
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectionRate
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectedTin
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.CompactSignals
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TreatingInterference
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.InformationScoreAC
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.InformationScore
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TestRates
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IidThreshold
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TinEnsemble
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TinSelection
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TinNoise
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TestDecoder
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.CodebookDraw
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.JacobianCriterion
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.JacobianNecessary
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ChartVariation
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FreeVariations
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.JacobianGeneric
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockGraphs
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.JacobianSufficiency
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ImplicitRange
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TupleClosed
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TensorAlgebraic
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TensorEquivalence
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TensorExistence
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TensorExtraction
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TensorDual
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TensorIncidence
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MultiProjective
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConicVanishing
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectiveProjection
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectiveFiber
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AdditiveObservation
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SignalLaw
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SignalChain
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentShift
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianUpper
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.JointMajorant
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MixtureRow
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianRatio
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.NoiseCost
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FloorCost
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AuxiliaryOutput
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DensityMajorant
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.InterferenceDimension
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeParameters
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DigitSeparation
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GenericFeasibility
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AlgebraicNull
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ChannelSections
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.JacobianCertificate
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IncidenceDimension
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.CoordinateCharts
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GreedyFilling
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DigitCounting
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ExactDimension
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.OperationalMeasurability
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.OrthogonalLayers
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectionCollision
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.Quantization
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.RestrictedProjection
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.StandardGaussianChannel
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TwoUserEnvelope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp

/-! The alignment envelope, hull flag, and quotient inequalities for the constant MIMO interference channel. -/

open scoped BigOperators
open Module

namespace InfoTheory.PaperProofs.MimoIcConstantDof

private theorem point_above_line {K M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hregime : (M : ℝ)/N + (N : ℝ)/M ≤ (K : ℝ)-1)
    (hcount : AttainableDimensionCount K M N) {p : DimensionPair M N}
    (hp : Attainable K M N p) :
    ((N : ℝ)/M) * p.1.val ≤ p.2.val := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  let x : ℝ := p.1.val
  let y : ℝ := p.2.val
  have hxM : x ≤ M := by dsimp [x]; exact_mod_cast (show p.1.val ≤ M by omega)
  have hy₀ : 0 ≤ y := by positivity
  by_contra! hbelow
  change y < (N : ℝ)/M*x at hbelow
  have hx₀ : 0 < x := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hNp.le hMp.le) h
    linarith
  have hyN : y < N := hbelow.trans_le (by
    calc
      _ ≤ ((N : ℝ)/M)*M := mul_le_mul_of_nonneg_left hxM (by positivity)
      _ = N := div_mul_cancel₀ _ hMp.ne')
  have hdim := hcount p hp (by dsimp [x] at hx₀; exact_mod_cast hx₀)
    (by dsimp [y] at hyN; exact_mod_cast hyN)
  change ((K : ℝ)-1)*x*((N : ℝ)-y) ≤ x*((M : ℝ)-x)+y*((N : ℝ)-y) at hdim
  have h₁ : ((M : ℝ)-x)/((N : ℝ)-y) < (M : ℝ)/N := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hyN) hNp]
    have h := (lt_div_iff₀ hMp).mp (show y < (N : ℝ)*x/M by
      convert hbelow using 1
      ring)
    nlinarith
  have h₂ : y/x < (N : ℝ)/M := (div_lt_iff₀ hx₀).mpr hbelow
  have hsum : ((K : ℝ)-1) ≤ ((M : ℝ)-x)/((N : ℝ)-y) + y/x := by
    have h := (le_div_iff₀ (mul_pos hx₀ (sub_pos.mpr hyN))).mpr (by
      simpa only [mul_assoc] using hdim)
    refine h.trans_eq ?_
    field_simp [hx₀.ne', (sub_pos.mpr hyN).ne']
  linarith

set_option maxHeartbeats 600000 in
/-- The convex envelope and numerical DoF crossing in Corollary 1, given the
dimension-count implication of Proposition 3(2). -/
theorem decompositionEnvelope {K M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hregime : (M : ℝ)/N + (N : ℝ)/M ≤ (K : ℝ)-1)
    (hcount : AttainableDimensionCount K M N) :
    (∀ x ∈ Set.Icc 0 (M : ℝ), envelope K M N x = ((N : ℝ)/M)*x) ∧
      envelopeDoF K M N = (M : ℝ)*N/(M+N) := by
  classical
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hlower (x y : ℝ) (w : DimensionPair M N → ℝ) (h₀ : ∀ p, 0 ≤ w p)
      (hs : ∀ p, ¬ Attainable K M N p → w p = 0)
      (hx : (∑ p, w p * p.1.val) = x) (hy : (∑ p, w p * p.2.val) = y) :
      ((N : ℝ)/M)*x ≤ y := by
    rw [← hx, ← hy, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    by_cases hp : Attainable K M N p
    · calc
        _ = w p * (((N : ℝ)/M) * p.1.val) := by ring
        _ ≤ w p * p.2.val :=
          mul_le_mul_of_nonneg_left (point_above_line hM hN hregime hcount hp) (h₀ p)
    · simp [hs p hp]
  have he (x : ℝ) (hx : x ∈ Set.Icc 0 (M : ℝ)) :
      envelope K M N x = ((N : ℝ)/M)*x := by
    let t := x/(M : ℝ)
    have ht : 0 ≤ t := div_nonneg hx.1 hMp.le
    have ht₁ : t ≤ 1 := (div_le_one hMp).mpr hx.2
    let w (p : DimensionPair M N) :=
      (if p = full M N then t else 0) + (if p = origin M N then 1-t else 0)
    have hw (p : DimensionPair M N) : 0 ≤ w p := by
      unfold w
      split_ifs <;> linarith
    have hws (p : DimensionPair M N) (hp : ¬ Attainable K M N p) : w p = 0 := by
      have hf : p ≠ full M N := by rintro rfl; exact hp (attainable_full K M N)
      have hz : p ≠ origin M N := by rintro rfl; exact hp (attainable_origin K M N)
      simp [w, hf, hz]
    have htot : (∑ p, w p) = 1 := by simp [w, Finset.sum_add_distrib]
    have hsingle (p : DimensionPair M N) (c : ℝ) (f : DimensionPair M N → ℝ) :
        (∑ q, (if q = p then c else 0) * f q) = c * f p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        simp [hqp]
      · simp
    have hsum (f : DimensionPair M N → ℝ) :
        (∑ p, w p * f p) = t * f (full M N) + (1-t) * f (origin M N) := by
      simp_rw [w, add_mul, Finset.sum_add_distrib]
      rw [hsingle, hsingle]
    have hxw : (∑ p, w p * p.1.val) = x := by
      rw [hsum (fun p => p.1.val)]
      simp [full, origin, t, hMp.ne']
    have hyw : (∑ p, w p * p.2.val) = ((N : ℝ)/M)*x := by
      rw [hsum (fun p => p.2.val)]
      simp [full, origin, t]
      ring
    exact IsLeast.csInf_eq ⟨⟨w, hw, hws, htot, hxw, hyw⟩,
      fun y ⟨v, hv, hs, _, hxv, hyv⟩ => hlower x y v hv hs hxv hyv⟩
  refine ⟨he, ?_⟩
  have hsum : 0 < (M : ℝ) + N := add_pos hMp hNp
  let d : ℝ := (M : ℝ)*N/(M+N)
  have hd : d ∈ Set.Icc 0 (M : ℝ) := by
    refine ⟨by positivity, (div_le_iff₀ hsum).mpr ?_⟩
    nlinarith
  have hde : d + ((N : ℝ)/M)*d = N := by
    dsimp [d]
    field_simp
  apply IsGreatest.csSup_eq
  refine ⟨⟨hd, by rw [he d hd, hde]⟩, ?_⟩
  rintro x ⟨hx, h⟩
  rw [he x hx] at h
  by_contra! hgt
  have hprod := mul_lt_mul_of_pos_left hgt (div_pos hNp hMp)
  linarith

/-- The geometric conclusion of Corollary 1, without a dimension-count premise. -/
theorem regimeTwoEnvelope {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (hregime : (M : ℝ)/N + (N : ℝ)/M ≤ (K : ℝ)-1) :
    (∀ x ∈ Set.Icc 0 (M : ℝ), envelope K M N x = ((N : ℝ)/M)*x) ∧
      envelopeDoF K M N = (M : ℝ)*N/(M+N) :=
  decompositionEnvelope hM hN hregime (attainableDimensionCount hK M N)

run_cmd do
  for result in #[``regimeTwoEnvelope, ``attainable_fullReceive, ``attainable_fullTransmit_iff, ``attainableEndpoints,
      ``envelope_minimum, ``envelope_convex, ``envelope_monotone_endpoints,
      ``envelope_piecewise_linear, ``envelope_vertices_attainable, ``envelope_crossing_bounds,
      ``decompositionEnvelope, ``abscissa_in_interval, ``envelope_le_attainable,
      ``Configuration.interference_le, ``Configuration.functional_modular,
      ``Configuration.minimizes_receive, ``Configuration.minimizes_nested,
      ``Configuration.exists_largest_minimizer, ``Configuration.universalTuples_of_not_mem_exceptional,
      ``Configuration.largest_minimizer_uniform, ``Configuration.uniform_minimizes_of_support,
      ``Configuration.exists_minimizer_of_strict_support, ``Configuration.hull_flag_of_support,
      ``Configuration.hull_flag, ``Configuration.quotient_layer_span,
      ``Configuration.quotient_complex_product_inequality, ``Configuration.real_product_of_complex,
      ``Configuration.quotient_real_product_inequality, ``Configuration.quotient_receive_equiv,
      ``Configuration.orthogonalLayer_finrank, ``Configuration.orthogonalCrossMap_eq_quotient,
      ``Configuration.orthogonal_layer_span, ``Configuration.orthogonal_complex_product_inequality,
      ``Configuration.orthogonal_real_product_inequality, ``Configuration.orthogonal_edge_product_subspaces,
      ``two_user_attainable_iff, ``two_user_envelope, ``two_user_envelope_sumDoF,
      ``mem_gainMonomials, ``gainDimension_ratio_liminf, ``exists_gainMonomialBasis,
      ``gainDigits_card, ``signedGainDigitSums_card_le, ``digitCounting,
      ``floor_difference_le, ``clippedQuantizedEntropy_eq, ``quantizedObservation_lowerBound,
      ``quantizedGaussianObservation_lowerBound, ``floorQuantizedGaussian_lowerBound,
      ``realCoordinateDistance_lt_of_floor_eq, ``latticeFloor_collision_probability,
      ``latticeFloor_collision_le_energy, ``entropy_ge_collisionEntropy,
      ``floorQuantizedEntropy_ge_collisionEntropy, ``floorQuantizedEntropy_ge_log_energy,
      ``mimoRateAchievable_measurableSet, ``mimoOperationalCapacityDoF_measurable,
      ``mimoRestrictedProjection_lowerInformationDimension,
      ``quantizationGaussianJoint_eq_compProd, ``vectorGaussian_eq_withDensity,
      ``Layers.mono, ``Layers.slope_mono, ``Layers.locate, ``Layers.fill,
      ``Layers.support, ``Layers.greedy_minimum, ``Layers.converse,
      ``pivot_vectors, ``graphVector_eq, ``graph_chart, ``linkMap_single,
      ``chartLink_covers, ``chart_cover, ``linkIndex_card, ``link_dimension, ``chart_dimension,
      ``chart_differentiable, ``dimension_cover, ``attainableDimensionCount,
      ``surjective_of_modular_rank, ``jacobian_cast, ``modular_jacobian_surjective, ``modular_attainable,
      ``section_transfer, ``integer_rate_measurable, ``lift_symmetric_power,
      ``ae_symmetric_rate, ``normalized_bounds, ``symmetric_sum_le,
      ``lower_dof_of_symmetric, ``dof_of_sections,
      ``line_exception_finite, ``polynomial_nonzero_ae, ``AlgebraicSet.ae_avoid, ``algebraic_finite_union,
      ``crossMaps_entries, ``feasible_all_coordinates, ``generic_tuple_iff, ``generic_permute_iff,
      ``generic_uniform_iff, ``exceptional_finite_union, ``exceptional_locus, ``dof_of_generic_inputs,
      ``power_series_separate, ``digit_separation, ``uniform_digit_entropy,
      ``real_null_of_dimH_zero, ``hochman_interval, ``hochman_specialization,
      ``good_depth, ``good_digit_range, ``choose_contraction, ``edge_window,
      ``alphabet_dimension, ``gain_log_slack, ``edge_load_bound, ``edge_parameters,
      ``digit_series_summable, ``digit_series_prefix, ``compact_digit_support,
      ``digit_series_cell_count, ``digit_series_entropy, ``digit_series_dimension,
      ``interference_dimension_bound, ``edge_interference_slack,
      ``klDiv_le_density_majorant,
      ``jointMutualInformation_add_klDiv_output, ``jointMutualInformation_le_klDiv_prod,
      ``floorCost_entropy_nonneg, ``floorCost_integrable_and_integral,
      ``noiseCost_residualLaw, ``noiseCost_integrable_and_integral_le,
      ``vectorGaussianPDF_ratio, ``vectorGaussian_eq_withDensity_ratio, ``gaussianLogRatio_le,
      ``vectorGaussian_le_floorOutputMixture,
      ``compProd_le_density_majorant,
      ``floorQuantizedGaussian_upperBound, ``floorQuantizedGaussian_estimate,
      ``independentShiftJoint_probability, ``independentShiftJoint_map_input,
      ``independentShiftJoint_information_le,
      ``jointMutualInformation_signal_le,
      ``quantizationGaussianJoint_add_signal,
      ``additiveObservation_chain, ``additiveObservation_lowerBound,
      ``projectiveFiber_separator,
      ``projective_projection,
      ``homogeneous_eval_vanish,
      ``multiProjective_projection,
      ``tensorLocus_elim,
      ``finrank_coordinateAnnihilator, ``coordinateAnnihilator_twice,
      ``subspace_of_minor_tensor,
      ``exists_minor_tensor,
      ``tupleSet_tensor_iff,
      ``tensorLocus_algebraic, ``tensorLocus_conic,
      ``tuple_closedness, ``generic_exceptional_locus,
      ``implicit_range,
      ``jacobian_sufficient, ``modular_rank_attainable,
      ``graph_blocks_feasible,
      ``badJacobianBlocks_algebraic, ``badJacobianBlocks_proper,
      ``exists_free_variations,
      ``chartLink_variation,
      ``jacobian_necessary,
      ``jacobian_criterion, ``jacobian_generic,
      ``independent_select, ``independent_select_extra, ``inputOutputLaw_prob,
      ``intended_symbol, ``competing_symbol, ``iid_pair_map,
      ``exists_test_decoder, ``test_decoder_error,
      ``tinNoiseLaw_map_add, ``coherentGaussianDensity_setIntegral_eq_tinNoise,
      ``exists_good_book, ``measurable_tinOutput, ``tinOutput_block,
      ``tinJointLaw_prob, ``measurable_tinCandidates, ``tin_user_error,
      ``tin_power, ``tinFailure_measurable, ``tin_average_error, ``tin_block_feasible,
      ``iid_exp_moment, ``iid_threshold_Q, ``iid_threshold_P, ``iid_threshold,
      ``eventually_rate_test,
      ``exists_information_score_of_not_ac,
      ``exists_information_score_of_ac,
      ``tin_achievable_of_scores, ``treating_interference_as_noise,
      ``compact_signal_image, ``scaled_power_control, ``compact_projection_rate,
      ``jointMutualInformation_map_le, ``projectedTin_law, ``projectedTin_information_le,
      ``projectionRate_of_dimensions,
      ``projected_dimension_rate,
      ``realFrame_orthonormal,
      ``exact_dimension_pair,
      ``continuous_pairSignals, ``pairSignals_distance, ``mimoRestrictedProjection_pairSignals,
      ``ae_linear_surjection, ``effectiveDirect_surjective, ``ae_effectiveDirect,
      ``continuous_synthesize, ``splitChannel_direct, ``splitChannel_cross,
      ``projectedDirect_synthesize, ``projectedCrossLaw_split,
      ``exists_subspace_frame, ``synthesize_mem, ``exists_receive_frame,
      ``tinNoiseLaw_receiver, ``tinNoiseLaw_receiver_standard, ``complex_realification_sum,
      ``projected_realification_apply, ``tinNoiseLaw_projection_reduction,
      ``orthonormal_rows_dual_sq, ``standardGaussian_charFunDual, ``standardGaussian_map_orthonormal_rows,
      ``tinNoiseLaw_map_orthonormal_rows,
      ``compact_map_signal, ``pair_information_lower,
      ``uniformCube_probability, ``uniformCube_compact_support, ``uniformCube_ae_interior,
      ``dimensionBall_volume, ``uniformCube_interior_ball, ``uniformCube_exact,
      ``exists_uniform_signal, ``exists_uniform_signal_zero,
      ``exactDimensional_dirac_zero, ``vertex_projectedCrossLaw,
      ``frameInputs_prob, ``frameInterference_prob, ``frame_total_law, ``ae_frame_rate,
      ``vertex_nonpositive_rate, ``vertex_common_direct_sections,
      ``vertex_configuration_rate, ``vertex_attainable_rate,
      ``digitLaw_probability, ``scalar_digit_exact_of_hausdorff,
      ``scalar_exact_positive_mass_set, ``scalar_disjoint_ball_packing, ``scalar_exact_mass_and_packing,
      ``edgeScalarVectorLaw_prob, ``edgeDigitPair_prob, ``edgeDigitPair_compact, ``edgeDigitPair_exact,
      ``edgeInput_zero, ``edgeInput_succ, ``edgeInput_prob, ``edgeInput_compact, ``edgeInput_exact,
      ``exists_edge_nested_frame, ``exists_edge_receive_frame, ``edge_cross_coefficients,
      ``vectorDigitSeries_measurable, ``vectorDigitLaw_probability, ``vectorDigitLaw_compact,
      ``vectorDigitSeries_linear, ``vectorDigitLaw_map_linear,
      ``scalar_mass_finite_cover, ``scalar_mass_finite_cover_cost,
      ``signedGainDigitSums_of_finite, ``complex_sum_signed_digits, ``paddedDigitVectors_card,
      ``mem_paddedDigitVectors, ``padded_complex_digit_vectors, ``edgePaddedDigitVector_mem,
      ``iidWords_pair, ``vectorDigitLaw_append,
      ``scalar_mass_hausdorff_bound, ``scalar_exact_hausdorff_le, ``scalar_digit_exact_lower,
      ``projectedCross_synthesize_matrix, ``projectedCross_synthesize_high, ``edgeHighGain_mem_enumeration,
      ``edgeHighLinear_pack, ``projectedCross_eq_edgeHighLinear, ``projectedCross_eq_edgeHighLinear_of_configuration,
      ``iidWords_pi, ``vectorDigitLaw_pi_linear,
      ``padded_interference_dimension, ``scalar_digitLaw_compact, ``edge_rate_fixed_gap,
      ``edge_rate_from_digit_interference,
      ``edgeHighCoordinates_index, ``edgeHighCoordinates_continuous, ``edgeHighCoordinates_pair,
      ``edgeHighLaw_prob, ``edgeHighCoordinates_law,
      ``edgeScalarVectorLaw_digit, ``edgeDigitPair_digit, ``edgePairReorder_append,
      ``digitSeries_compact_range, ``vectorDigitLaw_words_of_mem,
      ``edgePackHigh_eq_flatten, ``edgeFlatten_complex, ``edgeFamilyLinear_eq_padded,
      ``edgeFrameInterference_digitLaw, ``edgeFrameInterference_exact_words,
      ``edgeHighAlphabetLaw_prob, ``edgeHighLaw_digit, ``edgeHighDigit_coord, ``edgeHighDigit_complex_mem,
      ``edge_configuration_rate,
      ``nested_uniform_common_support, ``envelopeDoF_crossing_eq, ``envelope_segment_common_support,
      ``supported_nested_crossing, ``envelope_crossing_dichotomy,
      ``crossMaps_eq_vertexCrossMap, ``configuration_physical, ``generic_achievability,
      ``ae_achievable_lower_dof,
      ``smoothedConditional_markov, ``smoothedJoint_eq_compProd, ``smoothedJoint_probability,
      ``smoothedJoint_condKernel, ``smoothedConditional_apply,
      ``smoothedConditionalDensity_measurable, ``smoothedConditional_eq_withDensity,
      ``vectorGaussianPDF_standard_le, ``smoothedConditionalDensity_le,
      ``vectorGaussian_coordinate_sq_integrable, ``smoothedJoint_coordinate_sq_integrable,
      ``smoothedConditional_coordinate_sq_ae,
      ``usersProductKernel_markov, ``users_lintegral_product, ``usersJoint_prob, ``usersJoint_fst,
      ``usersJoint_disintegrate, ``usersJoint_condKernel, ``usersOutputJoint_disintegrate,
      ``usersOutputJoint_condKernel, ``usersOutputJoint_probability,
      ``smoothedConditional_ajn_integrable,
      ``conditionalReferenceKL_coarsen, ``conditionalReferenceKL_eq_lintegral,
      ``conditionalReferenceKL_pair_chain,
      ``gaussianShiftKernel_apply, ``varianceSmoothedJoint_eq_compProd,
      ``varianceSmoothedJoint_prob, ``varianceSmoothedJoint_condKernel, ``varianceSmoothedConditional_apply,
      ``varianceSmoothedDensity_measurable, ``varianceSmoothedConditional_eq_withDensity,
      ``vectorGaussianPDF_variance_le, ``varianceSmoothedDensity_le,
      ``mimoConditionalOutput_probability, ``mimoConditionalOutput_apply, ``mimoMessageObservation_probability,
      ``finite_uniform_fano_nats, ``decodedFiniteLaw_error, ``mimo_decoded_error_le, ``decoded_fano_joint,
      ``mimo_fano_of_decoded_conditions, ``mimo_fano_of_uniform_marginal, ``mimo_fano,
      ``varianceGaussian_coordinate_sq_integrable, ``varianceJoint_coordinate_sq_integrable,
      ``varianceConditional_coordinate_sq_ae, ``varianceConditional_ajn_integrable,
      ``vectorGaussian_scale, ``noiseVariance_ne_zero, ``varianceSmoothedJoint_eq_scale,
      ``conditionalReferenceEntropy_coarsen, ``conditionalReferenceKL_kernel_measurable,
      ``conditionalReferenceKL_toReal_integral, ``conditionalReferenceEntropy_pair_chain,
      ``conditionalReferenceEntropy_eq_kernel_integral,
      ``conditionalReferenceEntropy_kernel_integrable, ``integrate_conditional_layer,
      ``varianceSmoothedConditionalReferenceKL_ne_top_of_bound,
      ``reference_density_entropy, ``bounded_density_reference_kl, ``standard_vector_gaussian_log_density,
      ``standard_vector_gaussian_cost_integrable, ``bounded_density_gaussian_entropy,
      ``varianceSmoothedConditionalReferenceKL_standard_ne_top,
      ``ajn_centered_conditional_layer,
      ``translated_rnDeriv, ``translated_density_entropy, ``translated_ajn_integrable, ``translated_ac,
      ``translated_second_moment, ``centered_mean_zero, ``ajn_admissible_translate, ``ajn_center_law, ``translated_pi_linear,
      ``linearMap_coordinate_sq_integrable, ``vectorGaussian_linear_coordinate_sq_integrable,
      ``gaussian_linear_invertible_le_volume,
      ``gaussian_orthonormal_factor_le_volume,
      ``ajnDensity_eq_of_density, ``ajnEntropy_eq_reference_of_density,
      ``ajn_uncentered_pointwise, ``ajn_conditional_layer,
      ``ajnDensity_representation, ``conditionalReferenceEntropy_ae_ajn,
      ``ajn_reference_conditional_layer,
      ``surjective_matrix_linearIndependent_rows,
      ``independent_rows_orthonormal_decomposition,
      ``product_subspace_map_eq, ``coordinate_product_image, ``ajn_geometry_of_coordinate_cross,
      ``orthogonal_edge_ajn_geometry, ``coordinateCrossSum_single, ``orthogonal_edge_crossSum_geometry,
      ``surjective_matrix_gaussian_le_volume, ``surjective_linear_gaussian_le_volume,
      ``conditionalReferenceKL_standard_ne_top_of_joint_bound,
      ``additiveJoint_volume, ``additiveJoint_le_volume,
      ``coordinate_sq_integrable_norm_sq, ``varianceSmoothed_condKernel_ajn, ``usersJoint_snd,
      ``usersOutputJoint_snd, ``usersOutputJoint_coordinate_sq, ``ajn_smoothed_conditional_layer,
      ``realFrame_synthesize, ``frameCoordinateEquiv_symm, ``frameCoordinateEquiv_apply,
      ``layer_frame_lower_orthogonal, ``realFrame_projectLayer, ``frame_coordinate_cross_physical,
      ``orthogonal_edge_frame_geometry,
      ``usersOutputJoint_additive,
      ``conditionalTranslate_fst, ``conditionalTranslate_condKernel, ``conditionalTranslate_referenceEntropy,
      ``nested_vectorGaussian_eq_flat,
      ``usersGaussian_map_le_volume,
      ``map_conditional_shift_prod, ``conditionalTranslate_joint_bound, ``coarsen_joint_bound,
      ``conditional_shift_coarsen_entropy,
      ``conditionalReferenceKL_output_equiv, ``conditionalReferenceEntropy_output_equiv,
      ``blockSplit_apply, ``blockSplit_map_pi, ``conditional_block_last_step, ``conditional_block_empty,
      ``conditional_block_prefix_kl_finite, ``conditional_block_chain,
      ``additiveJoint_fst, ``usersSmoothedOutput_joint_bound,
      ``usersSmoothedOutput_conditionalKL_ne_top,
      ``conditionalTranslate_coordinate_sq, ``ajn_smoothed_shifted_layer,
      ``smoothedBlockJoint_probability, ``latentPastJoint_probability, ``product_noise_split,
      ``smoothedBlockJoint_past_factor, ``latentPastJoint_coordinate_sq_integrable,
      ``receiverBlock_past_eq,
      ``blockUnflatten_apply, ``blockUnflatten_add, ``blockUnflatten_gaussian,
      ``blockFlatten_apply, ``smoothedBlockJoint_unflatten, ``smoothedBlockJoint_conditionalKL_ne_top,
      ``sum_conditional_block_layers,
      ``usersOutputJoint_map_inputs,
      ``blockOutputFlat_surjective, ``usersOutputJoint_map_output, ``usersSmoothedBlockOutput_conditionalKL_ne_top,
      ``smoothed_block_ajn_of_costs,
      ``timewiseLinear_surjective,
      ``conditionalTranslate_coarsen_kl_ne_top,
      ``receiverSmoothedBlock_conditionalKL_ne_top,
      ``blockPast_integrable_iff, ``smoothedBlock_coordinate_sq, ``smoothedBlock_reference_cost,
      ``receiverBlock_coordinate_sq, ``receiverBlock_reference_cost,
      ``smoothedBlockJoint_fst, ``blockPast_fst_fst, ``usersOutput_fst, ``receiverCurrentShift_moments,
      ``smoothed_block_ajn,
      ``dependentLayerSplit_apply, ``dependentLayerSplit_map_pi, ``dependent_layer_last_step,
      ``dependent_layer_empty, ``dependent_layer_prefix_kl_finite, ``dependent_layer_chain,
      ``smoothedLayerLaw_probability, ``layerLatentPast_probability, ``layerNoise_split,
      ``smoothedLayerLaw_past_factor, ``layerLatentPast_coordinate_sq_integrable,
      ``layerFrameGaussian_standard,
      ``triangularReceiver_past_eq,
      ``layerFrameGaussian_scaled,
      ``triangular_layer_ajn,
      ``dependent_layer_kl_last_step, ``dependent_layer_kl_empty, ``dependent_layer_kl_finite_of_steps,
      ``dependent_layer_chain_of_steps, ``unitReferenceJoint_kl, ``unitReferenceJoint_entropy,
      ``dependent_layer_unconditional_chain_of_steps, ``dependent_pi_withDensity, ``conditionalReferenceEntropy_conditioning_equiv,
      ``conditionalReferenceEntropy_add_unit, ``dependent_layer_density_entropy_of_steps,
      ``dependentLayerPastJoint_unit_eq,
      ``layerGaussian_reindex,
      ``layerGaussianCost_measurable, ``triangular_layers_ajn_of_chain_conditions,
      ``layerTimeGaussian_swap,
      ``layerNoiseExtraction_law, ``layerNoiseExtraction_block_law,
      ``dependentLayerPast_integrable_iff, ``triangular_layers_ajn,
      ``canonicalDensity_representation, ``canonical_dependent_layer_entropy_of_steps, ``canonical_gaussian_layer_entropy_of_steps,
      ``layerPhysicalNoisyLaw_eq_smoothed, ``layerCleanCoordinates_sq_integrable,
      ``triangular_receiver_step_bounds, ``triangular_layers_variable_ajn,
      ``layerGaussianCost_eq_log_density, ``layerGaussianCost_integrable, ``layer_canonical_eq_unit_reference,
      ``layer_conditional_canonical_entropy,
      ``conditionalReferenceEntropy_eq_canonical_integral,
      ``triangular_layers_canonical_ajn,
      ``layerSynthesizeLinear, ``physicalCrossLayerMap, ``physicalHigherLayerShift,
      ``fin_sum_prefix_of_later_zero, ``physicalCrossLayerMap_apply, ``physicalCross_expansion,
      ``realFrame_eq_zero_of_lower, ``physicalCrossLayerMap_eq_zero_of_flag, ``physicalCrossLayerMap_diagonal_geometry,
      ``physicalCross_eq_triangular, ``physicalHigherLayerShift_measurable, ``physicalHigherLayerShift_sq_integrable,
      ``topFirstEdgeFlag_of_hull_flag,
      ``flag_transmit_layers_orthogonal, ``flag_transmit_frame_orthonormal,
      ``layerFrameCoordinate_complex, ``layerFrame_reconstruct,
      ``flag_transmit_frame_span_of_card,
      ``reverse_hull_frame_card,
      ``physicalNoisyInputLaw_probability, ``physicalNoisyInputLaw_map_coordinates, ``physicalCrossOutputLaw_eq_triangular,
      ``physicalCrossOutputLaw_snd_eq_triangular,
      ``reverse_hull_transmit_frame_span,
      ``envelope_affine_unit_interval,
      ``layerLatentPast_prefix_sq, ``layerPhysicalNoisyLaw_probability,
      ``layered_flag_triangular_entropy, ``layered_physical_entropy,
      ``gaussian_noise_split_of_rows,
      ``gaussian_complement_matrix, ``gaussian_noise_split_of_psd,
      ``envelope_unit_slope_mono, ``envelope_strict_unit_change_attainable,
      ``scaled_vector_gaussian_log_density, ``bounded_density_scaled_gaussian_entropy, ``canonical_scaled_gaussian_entropy,
      ``envelope_affine_of_unit_slope_run,
      ``forget_conditioning_eq_unit, ``conditional_reference_le_marginal_entropy, ``conditional_scaled_gaussian_entropy,
      ``finite_breakpoints_enumerate,
      ``envelopeGridBreakpoints_endpoints, ``envelopeGridBreakpoints_bound, ``envelopeUnitSlope_eq_of_no_breakpoint,
      ``gaussian_small_scale_psd,
      ``envelope_grid_breakpoint_attainable, ``envelope_ordered_grid_vertices,
      ``gaussian_noise_split_all_blocks, ``gaussian_noise_split_joint,
      ``envelope_complete_hull_vertices,
      ``gaussian_uniform_half_residual,
      ``envelope_layers_and_hull_flag,
      ``canonicalDensityEntropy_map_equiv,
      ``gaussian_half_complement_matrix, ``gaussian_half_noise_split,
      ``gaussian_uniform_half_residual_dependent,
      ``normalize_finite_code_bounds,
      ``blockUnflatten_volume,
      ``gaussian_uniform_half_split_all_blocks,
      ``Layers.converse_quantitative,
      ``achievable_sum_le_of_finite_code_bounds,
      ``physicalNoiseStandardCoordinates_law, ``physicalNoiseMatrix_apply, ``physical_noise_split,
      ``physical_noise_split_half, ``physical_noise_split_half_all_blocks,
      ``map_density_equiv, ``block_scaled_gaussian_entropy,
      ``mimoSumCapacity_le_of_finite_code_bounds, ``upper_dof_of_finite_code_bounds,
      ``independentPostprocessJoint_probability, ``independentPostprocessJoint_information_le, ``mimo_direct_information_of_postprocess,
      ``directSmoothedInputJoint_probability, ``directRealObservation_postprocess, ``directRealObservation_information_le,
      ``vectorGaussian_coordinate_sq_integral, ``smoothedBlock_energy_le,
      ``bounded_density_ajn_entropy_lower,
      ``gaussianDensityCeiling_pos, ``varianceConditional_entropy_lower,
      ``directRealObservation_probability, ``directInterferedObservation_information_le,
      ``mimoConditionalOutput_eq_noise,
      ``varianceSmoothed_referenceEntropy_lower,
      ``blockFlatten_gaussian_cost, ``smoothedBlock_referenceEntropy_lower,
      ``triangular_input_entropy_lower,
      ``realFrame_coordinate_sq_le, ``realFrame_energy_le, ``complexLinearMap_energy_le,
      ``complexLinearMap_block_energy_le,
      ``mimoUniformMessage_probability, ``mimoMessageProduct_probability, ``mimoMessageProduct_eq_uniform,
      ``mimoMessageProduct_split,
      ``conditional_block_le_marginal_entropy,
      ``conditional_block_scaled_entropy_upper,
      ``mimoMessageObservation_eq_product_noise,
      ``varianceSmoothedMarginalDensity_measurable, ``varianceSmoothedMarginal_eq_withDensity, ``varianceSmoothedMarginalDensity_le,
      ``varianceSmoothedMarginal_real_density,
      ``codeInputLaw_probability, ``codeInputLaw_coordinate_integrable, ``codeInputLaw_energy_le,
      ``smoothedBlock_marginal_real_density,
      ``smoothedBlock_referenceEntropy_upper,
      ``layerLatentPast_energy_eq,
      ``triangular_input_entropy_upper,
      ``mimoOutputComplex_real, ``mimoReceiverQuadratures_law, ``mimoReceiverQuadratures_block_law,
      ``mimoOutputComplex_noise,
      ``mimoUserInputJoint_probability, ``mimoOtherMessageLaw_probability, ``mimoInterferenceLaw_probability,
      ``mimoMessage_signal_interference_independent,
      ``mutualInformation_eq_reference_entropy_difference,
      ``layerFrameCoordinate_eq_realFrame, ``physical_layer_energy_le,
      ``physicalLayerEnergyFactor_nonneg, ``layerCleanCoordinates_energy_le,
      ``mimoCleanJoint_probability, ``mimoOutputReal_energy, ``mimoCleanJoint_moments,
      ``mimoReceiverGain_nonneg, ``mimoCleanReceiver_energy, ``mimoCleanJoint_energy,
      ``mimoReceiver_real_mean_noise, ``mimoReceiver_real_law_eq_smoothed,
      ``mimoSmoothedReceiver_entropy_upper,
      ``mimoReceiverOutputEntropy_le,
      ``physicalCleanLayerLaw_probability, ``physical_input_layer_entropy_upper, ``physical_input_layer_entropy_lower,
      ``codeUniformMessageLaw_probability, ``physical_code_layer_entropy_bounds,
      ``klDiv_prod_common_left, ``independent_shift_information_entropy,
      ``physicalCodeLayerBoxConstant_nonneg, ``physical_code_layer_sum_boxes,
      ``smoothed_input_layer_entropy_chain,
      ``mimoCleanReceiver_split, ``mimoMessageObservation_real_eq_directInterfered, ``mimoMessageObservation_information_le_smoothed,
      ``canonical_entropy_eq_gaussian_reference, ``independent_shift_information_canonical,
      ``mimo_uniform_direct_cross_half,
      ``conditionalSmoothedLayerJoint_probability, ``conditionalLayerLatentPast_probability, ``conditionalSmoothedLayerJoint_past_factor,
      ``blockIndependentShift_flatten, ``blockIndependentShift_information_entropy,
      ``conditionalLayerLatentPast_coordinate_sq, ``conditionalSmoothedLayer_entropy_lower,
      ``mimoMessage_interference_independent, ``mimoMessageObservation_real_eq_independentShift,
      ``smoothedBlock_flat_moments, ``smoothedBlock_flat_conditionalKL, ``smoothedBlock_flat_marginal_bounds,
      ``smoothed_input_reference_eq_layer_sum,
      ``conditionalSmoothedLayerJoint_snd, ``conditionalSmoothedLayer_information_le,
      ``mimoInterferenceJoint_probability, ``mimoInterferenceJoint_moments, ``mimoNoisyInterferenceLaw_eq_smoothed,
      ``mimoMessageCleanJoint_probability, ``mimoMessageCleanJoint_moments, ``mimoMessageObservation_real_eq_smoothed,
      ``directSmoothedInputJoint_layer_coordinates,
      ``mimoNoisyInterferenceLaw_probability, ``mimoMessageObservation_information_eq_real, ``mimoMessageObservation_interference_entropy_of_finite,
      ``mimoMessageObservation_interference_entropy,
      ``mimoMessageObservation_information_ne_top, ``mimo_fano_interference_entropy,
      ``layer_coordinates_information_eq,
      ``blockIndependentShift_entropy_ge,
      ``mimoCrossNoiseQuadratures_law, ``mimoCrossNoiseStandard_law, ``mimoCrossNoiseMatrix_apply,
      ``mimoCrossNoise_reserved_half, ``mimoCrossNoise_reserved_half_blocks,
      ``physical_smoothed_input_information_le,
      ``unconditional_reference_pair_chain,
      ``mimoUserInputJoint_snd, ``physical_code_smoothed_information_le,
      ``mimoCrossUserNoiseQuadratures_law, ``mimoCrossUserNoise_reserved_half_blocks,
      ``conditional_entropy_independent_noise_lower,
      ``physical_code_direct_bound,
      ``mimoCrossPackedMap_apply, ``mimoCrossUserNoise_pack, ``mimoCrossPackedMap_noisy,
      ``physical_code_layered_entropy,
      ``physicalNoisyInputLaw_pi,
      ``mimoCodeUserLaw_probability, ``mimoInterferenceLaw_eq_codeInputs,
      ``vectorGaussian_entropy_floor, ``blockGaussian_entropy_floor,
      ``physical_code_receiver_bound_of_entropy_comparison,
      ``reverse_hull_width_cost, ``reverse_hull_sum,
      ``mimoUserNoise_transpose,
      ``physical_code_finite_bounds_of_comparison,
      ``reverse_hull_frames,
      ``flag_receive_layers_orthogonal, ``flag_receive_frame_orthonormal,
      ``mimoSmoothedCrossLaw_eq_draw,
      ``canonical_entropy_eq_positive_reference, ``canonical_pair_entropy_chain,
      ``mimoNoisyInterferenceLaw_split,
      ``canonical_independent_complement_lower,
      ``vectorGaussian_standard_kl_ne_top,
      ``layerVolumeReindex_map,
      ``receive_frame_complement,
      ``mimoSmoothedCrossLaw_project,
      ``canonical_gaussian_complement_floor,
      ``mimoOutputNoise_sum_split,
      ``mimoNoisyInterferenceLaw_residual,
      ``layerTupleGaussianDensity_measurable, ``layerTupleGaussianDensity_pos, ``layerTupleGaussianReference_withDensity,
      ``layerTupleGaussianCost_integrable,
      ``layerComplementSplit_map,
      ``receive_full_frame_orthonormal,
      ``realFrameCoordinates_measurePreserving,
      ``receiveProjectionSplit_map,
      ``mimoSmoothedCrossLaw_probability, ``mimoReservedCrossLaw_probability, ``mimoResidualOutputLaw_probability,
      ``mimoResidual_entropy_lower] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
