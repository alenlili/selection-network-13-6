import LayerA1

/-! Shared exclusions on the twelve-wire balanced layer.
Every branch uses the full image of the indicated prefix. -/

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

namespace JointLayer
open Packed LastLayer StageCharges

theorem s180 : Excludes 12 6 26 0x371417011aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x371417011aab5719184668785641132301 2 [] [] [(35,2,3,false,[2]),(36,0,1,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(52,0,1,false,[3]),(54,16,17,true,[6]),(57,16,17,true,[9]),(58,16,17,true,[10]),(59,16,17,true,[11]),(70,0,1,false,[4]),(73,0,1,false,[]),(74,0,1,false,[]),(75,0,1,false,[]),(105,0,10,true,[9]),(106,21,23,true,[10]),(107,0,9,true,[11]),(154,0,10,false,[]),(155,16,18,true,[11]),(171,0,9,false,[])]
    (by decide +kernel) trivial

theorem s181 : Excludes 12 6 26 0x473a7a011aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x473a7a011aab5719184668785641132301 1 [(19,0x0,0x47133a7a011aab5719184668785641132301),(23,0xab9b8b7b6b584b39231907,0x96761071b1b9ba9552756486876542203210)] [] [(18,0,1,false,[1]),(22,21,23,true,[6]),(25,0,1,false,[]),(27,0,1,false,[]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(54,21,23,true,[6]),(55,16,4,false,[]),(57,16,4,true,[9]),(59,26,27,true,[11]),(103,5,7,false,[5]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,4,9,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s67,MirrorLayer.mirror 0x696701171b9bab5925574668785624022301 0x96761071b1b9ba9552756486876542203210 s122 (by decide +kernel),trivial⟩

theorem s182 : Excludes 12 6 26 0x473b7b011aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x473b7b011aab5719184668785641132301 1 [(23,0x0,0x17473b7b011aab5719184668785641132301)] [] [(18,0,1,false,[1]),(19,4,26,false,[]),(22,21,23,true,[6]),(25,0,1,false,[]),(26,0,1,false,[]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,9,true,[6]),(55,16,4,false,[]),(57,16,16,true,[9]),(58,16,9,false,[]),(103,5,7,false,[5]),(105,16,10,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,26,27,true,[10]),(154,16,10,false,[])]
    (by decide +kernel) ⟨s68,trivial⟩

theorem s183 : Excludes 12 6 26 0x473a7a151aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x473a7a151aab5719184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,16,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,16,false,[]),(54,21,23,true,[6]),(55,16,4,false,[]),(57,16,4,true,[9]),(59,26,27,true,[11]),(86,16,5,false,[5]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,16,5,false,[]),(103,5,7,false,[]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,4,9,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s184 : Excludes 12 6 26 0x473b7b151aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x473b7b151aab5719184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,16,16,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,16,false,[]),(54,16,9,true,[6]),(55,16,4,false,[]),(57,16,16,true,[9]),(58,16,9,false,[]),(86,16,5,false,[5]),(87,16,18,false,[5]),(89,16,18,false,[]),(90,16,5,false,[]),(103,5,7,false,[]),(105,16,10,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,26,27,true,[10]),(154,16,10,false,[])]
    (by decide +kernel) trivial

theorem s185 : Excludes 12 6 26 0x9b477b151aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b477b151aab5719184668785641132301 0 [] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[]),(90,4,5,false,[]),(103,5,7,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,25,26,true,[9]),(122,26,27,true,[10]),(154,25,26,true,[10])]
    (by decide +kernel) trivial

theorem s186 : Excludes 12 6 26 0x3717011a4aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3717011a4aab5719184668785641132301 1 [] [] [(18,0,1,false,[1]),(19,16,16,false,[]),(22,0,1,false,[1]),(25,0,1,false,[]),(26,0,1,false,[]),(27,0,1,false,[]),(35,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(54,16,17,true,[6]),(57,16,17,true,[9]),(58,16,17,true,[10]),(59,16,17,true,[11]),(105,20,21,true,[9]),(106,21,23,true,[10]),(107,21,23,true,[11]),(154,4,10,false,[]),(155,16,18,true,[11]),(171,4,9,false,[])]
    (by decide +kernel) trivial

theorem s187 : Excludes 12 6 26 0x3a7a011a4aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7a011a4aab5719184668785641132301 1 [(19,0x0,0x133a7a011a4aab5719184668785641132301)] [] [(18,0,1,false,[1]),(22,21,23,true,[6]),(23,18,9,false,[1]),(25,0,1,false,[]),(27,0,1,false,[]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,9,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,26,27,true,[11]),(103,5,7,false,[5,6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,4,9,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s69,trivial⟩

theorem s188 : Excludes 12 6 26 0x3a7a151a4aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7a151a4aab5719184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,16,false,[2]),(38,2,3,false,[2]),(39,16,9,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,16,false,[]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,26,27,true,[11]),(86,16,9,false,[]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,4,5,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,4,9,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s189 : Excludes 12 6 26 0x3b7b151a4aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b7b151a4aab5719184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,16,16,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,4,false,[]),(54,16,9,true,[6]),(55,16,16,false,[]),(57,16,16,true,[9]),(58,16,26,true,[10]),(86,16,9,false,[]),(87,16,18,false,[5]),(89,16,18,false,[]),(90,16,5,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,5,7,false,[7]),(154,4,10,false,[])]
    (by decide +kernel) trivial

theorem s190 : Excludes 12 6 26 0x13b7b1a4aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x13b7b1a4aab5719184668785641132301 1 [] [] [(18,0,1,false,[1]),(19,4,26,false,[]),(22,21,23,true,[6]),(23,5,7,false,[1,5]),(25,0,1,false,[]),(26,0,1,false,[]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,9,true,[6]),(55,16,16,false,[]),(57,16,16,true,[9]),(58,16,26,true,[10]),(103,5,7,false,[5,6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,5,7,false,[5,7]),(154,4,10,false,[])]
    (by decide +kernel) trivial

theorem s191 : Excludes 12 6 26 0x15133a7a4aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x15133a7a4aab5719184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,9,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,16,false,[]),(54,20,21,true,[6,9]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,21,22,true,[11]),(86,16,9,false,[]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,5,9,false,[5]),(103,4,10,false,[6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,0,1,false,[0]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s192 : Excludes 12 6 26 0x4714133a7aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x4714133a7aab5719184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(54,20,21,true,[6,9]),(55,16,4,false,[]),(57,16,4,true,[9]),(59,21,22,true,[11]),(103,9,10,false,[]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,4,9,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s193 : Excludes 12 6 26 0x4715133a7aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x4715133a7aab5719184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,9,false,[2]),(38,2,3,false,[2]),(39,16,4,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,16,false,[]),(54,20,21,true,[6,9]),(55,16,4,false,[]),(57,16,4,true,[9]),(59,21,22,true,[11]),(86,16,9,false,[]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,5,7,false,[]),(103,16,10,false,[]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,0,1,false,[0]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s194 : Excludes 12 6 26 0x117473b7bab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x117473b7bab5719184668785641132301 1 [(26,0x0,0x1a0117473b7bab5719184668785641132301)] [] [(18,0,1,false,[1]),(19,4,26,false,[]),(22,21,23,true,[6]),(23,0,1,false,[]),(25,0,1,false,[]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,9,true,[6]),(55,0,1,true,[7]),(57,16,16,true,[9]),(58,16,16,false,[]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,21,22,false,[]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s70,trivial⟩

theorem s195 : Excludes 12 6 26 0x1517473b7bab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x1517473b7bab5719184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,16,16,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,4,false,[]),(54,16,9,true,[6]),(55,16,26,true,[7]),(57,16,16,true,[9]),(58,16,16,false,[]),(86,16,9,false,[]),(87,16,5,false,[]),(89,16,18,false,[]),(90,16,16,false,[5]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,21,22,false,[]),(154,20,21,true,[10])]
    (by decide +kernel) trivial

theorem s196 : Excludes 12 6 26 0x1a0117477bab5719184668785641132301 :=
  ChargeStep.useChild 0x1a0117477bab5719184668785641132301 0xb3916096a6a7ba9552756486876542203210 0x9b79695b4a39281809 19 (by decide +kernel) (MirrorLayer.mirror 0x3b1906696a7aab5925574668785624022301 0xb3916096a6a7ba9552756486876542203210 s120 (by decide +kernel))

theorem s197 : Excludes 12 6 26 0x599b37171a9a4557184668785641132301 :=
  LayerReplay.replay validSix complete 0x599b37171a9a4557184668785641132301 0 [(57,0xab795b4638231901,0x87b8ba70976a95a952756486876542203210),(106,0xab9a8a784515,0x3a9b5aab477a141519184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(19,16,16,false,[]),(22,5,7,false,[1]),(25,16,16,false,[1]),(27,5,7,false,[1]),(35,2,3,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(54,21,23,true,[6]),(59,4,25,true,[10,11]),(105,16,9,false,[]),(107,21,23,true,[11]),(155,4,5,false,[])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x788bab0779a6599a25574668785624022301 0x87b8ba70976a95a952756486876542203210 s127 (by decide +kernel),s47,trivial⟩

theorem s198 : Excludes 12 6 26 0x353aab39799a4557184668785641132301 :=
  LayerReplay.replay validSix complete 0x353aab39799a4557184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(10,0,1,false,[0]),(18,16,21,false,[]),(21,5,11,false,[]),(22,21,23,true,[6]),(26,16,4,true,[10]),(37,2,3,false,[2]),(38,2,3,false,[2]),(42,2,3,false,[2]),(86,16,11,false,[]),(90,16,4,false,[]),(106,21,22,true,[10])]
    (by decide +kernel) trivial

theorem s199 : Excludes 12 6 26 0x151a4a1bab397957184668785641132301 :=
  LayerReplay.replay validSix complete 0x151a4a1bab397957184668785641132301 0 [(53,0xab9b796a574936291505,0x13676b9b077a685925574668785624022301),(59,0x6a574536271505,0x141a19696bab684a04494668785624022301),(107,0x6a5736271505,0x6842164619696bab04494668785624022301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(42,2,3,false,[2]),(54,21,23,true,[6]),(55,16,16,false,[]),(58,26,27,true,[10,11]),(86,4,10,false,[]),(87,16,18,false,[5]),(90,16,5,false,[]),(103,5,7,false,[6]),(106,21,23,true,[10]),(122,5,7,false,[7])]
    (by decide +kernel) ⟨s106,s87,s89,trivial⟩

theorem s200 : Excludes 12 6 26 0x6b1a4a1bab397957184668785641132301 :=
  LayerReplay.replay validSix complete 0x6b1a4a1bab397957184668785641132301 0 [(21,0x6a5736271505,0x6842164619696bab04494668785624022301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(19,4,10,false,[1]),(22,4,10,false,[1]),(23,16,16,false,[1]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,26,false,[2]),(42,2,3,false,[2]),(54,21,23,true,[6]),(55,16,16,false,[]),(58,26,27,true,[10]),(103,5,7,false,[5,6]),(106,21,23,false,[]),(122,5,7,false,[5,7])]
    (by decide +kernel) ⟨s89,trivial⟩

theorem s201 : Excludes 12 6 26 0x3b151a4a1bab7957184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b151a4a1bab7957184668785641132301 0 [(57,0x6a574536271505,0x141a19696bab684a04494668785624022301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,16,4,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(53,16,18,false,[]),(54,16,16,true,[6]),(55,16,18,false,[]),(58,16,16,false,[]),(86,4,10,false,[]),(87,16,18,false,[5]),(89,4,10,false,[]),(90,16,5,false,[]),(103,5,7,false,[6]),(105,21,22,true,[9]),(106,21,23,true,[10]),(122,5,7,false,[7]),(154,4,26,true,[10])]
    (by decide +kernel) ⟨s87,trivial⟩

theorem s202 : Excludes 12 6 26 0x35393717491a9a57184668785641132301 :=
  ChargeStep.useChild 0x35393717491a9a57184668785641132301 0x6bab151a1339794557184668785641132301 0xab8978573515 26 (by decide +kernel) (s71)

theorem s203 : Excludes 12 6 26 0x6a393717491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x6a393717491a9a57184668785641132301 0 [(53,0xab8978573515,0x6bab151a1339794557184668785641132301),(107,0xab8a796b58463a231901,0xa77097b5546a95a952756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(19,4,9,false,[1]),(22,5,7,false,[1,5]),(25,16,16,false,[]),(27,5,7,false,[1,5]),(35,2,3,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(54,4,9,false,[3]),(59,4,9,false,[3]),(105,20,21,true,[9]),(155,4,25,true,[11])]
    (by decide +kernel) ⟨s71,MirrorLayer.mirror 0x7a07795b45a6599a25574668785624022301 0xa77097b5546a95a952756486876542203210 s91 (by decide +kernel),trivial⟩

theorem s204 : Excludes 12 6 26 0x6a3b3717491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x6a3b3717491a9a57184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(19,5,7,false,[1,5]),(22,5,7,false,[1,5]),(25,5,7,false,[1,5]),(27,16,16,false,[]),(35,2,3,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(54,5,11,false,[3,5]),(57,21,23,false,[3]),(105,21,23,false,[]),(107,16,21,true,[11]),(155,4,25,true,[11])]
    (by decide +kernel) trivial

theorem s205 : Excludes 12 6 26 0x6b6a3717491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x6b6a3717491a9a57184668785641132301 0 [(57,0xab8a796b58463a231901,0xa77097b5546a95a952756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(19,16,16,false,[]),(22,16,16,false,[1]),(25,5,7,false,[1,5]),(27,5,7,false,[1,5]),(35,2,3,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(54,5,11,false,[3,5]),(59,16,21,true,[11]),(105,5,11,false,[5,6]),(155,21,23,false,[])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x7a07795b45a6599a25574668785624022301 0xa77097b5546a95a952756486876542203210 s91 (by decide +kernel),trivial⟩

theorem s206 : Excludes 12 6 26 0x9b6a3717491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b6a3717491a9a57184668785641132301 0 [(89,0x0,0x599b6a3717491a9a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(19,16,16,false,[]),(22,5,7,false,[1,5]),(25,16,16,false,[1]),(27,5,7,false,[1,5]),(35,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[2]),(43,2,3,false,[2]),(54,21,23,true,[6]),(57,4,9,false,[3]),(59,4,25,true,[11]),(105,4,9,false,[6]),(107,25,26,true,[11])]
    (by decide +kernel) ⟨s75,trivial⟩

theorem s207 : Excludes 12 6 26 0x599b3717491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x599b3717491a9a57184668785641132301 0 [(57,0,0x39599b3717491a9a57184668785641132301),(106,0x0,0x599b6a3717491a9a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(19,16,16,false,[]),(22,5,7,false,[1]),(25,16,16,false,[1]),(27,5,7,false,[1]),(35,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[2]),(43,2,3,false,[2]),(54,21,23,true,[6]),(59,4,25,true,[10,11]),(105,4,9,false,[]),(107,21,23,true,[11]),(155,16,5,false,[])]
    (by decide +kernel) ⟨charge validSix 0x39599b3717491a9a57184668785641132301 5 11 false 3 10 (by decide +kernel),s75,trivial⟩

theorem s208 : Excludes 12 6 26 0x599b3a17491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x599b3a17491a9a57184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(19,16,16,false,[]),(22,5,7,false,[1]),(25,16,16,false,[1]),(27,5,7,false,[1]),(35,16,4,false,[]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[2]),(43,2,3,false,[2]),(54,16,16,true,[6]),(55,16,18,false,[]),(57,16,18,false,[]),(59,16,18,true,[11]),(103,20,21,true,[7]),(105,4,9,false,[]),(107,21,23,true,[11]),(121,4,9,false,[]),(123,4,25,true,[11]),(155,16,5,false,[])]
    (by decide +kernel) trivial

theorem s209 : Excludes 12 6 26 0x599b6a17491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x599b6a17491a9a57184668785641132301 0 [(55,0x0,0x599b6a3717491a9a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(22,5,7,false,[1]),(25,4,4,false,[1]),(27,5,7,false,[1]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(103,20,21,true,[7]),(105,5,11,false,[6]),(107,25,26,true,[11]),(121,4,9,false,[]),(123,4,25,true,[11]),(155,4,5,false,[])]
    (by decide +kernel) ⟨s75,trivial⟩

theorem s210 : Excludes 12 6 26 0x55b1519491a9a57184668785641132301 :=
  ChargeStep.useChild 0x55b1519491a9a57184668785641132301 0x54b160b6a6a9869552756486876542203210 0xab9a8a584b382a1a08 19 (by decide +kernel) (MirrorLayer.mirror 0x451b066b6a9a685925574668785624022301 0x54b160b6a6a9869552756486876542203210 s110 (by decide +kernel))

theorem s211 : Excludes 12 6 26 0x3b5b1519491a9a57184668785641132301 :=
  ChargeStep.useChild 0x3b5b1519491a9a57184668785641132301 0x54b160b6a6a9869552756486876542203210 0x9b695b4a36231801 5 (by decide +kernel) (MirrorLayer.mirror 0x451b066b6a9a685925574668785624022301 0x54b160b6a6a9869552756486876542203210 s110 (by decide +kernel))

theorem s212 : Excludes 12 6 26 0x353aab3979499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x353aab3979499a57184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(18,16,21,false,[]),(21,5,11,false,[1]),(22,21,23,true,[6]),(23,16,18,false,[]),(26,16,4,true,[10]),(37,16,21,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(42,2,3,false,[2]),(86,16,11,false,[]),(87,16,18,false,[5]),(90,16,16,false,[]),(103,4,9,false,[6]),(106,21,22,true,[10]),(122,16,16,false,[])]
    (by decide +kernel) trivial

theorem s213 : Excludes 12 6 26 0x6b37171b9b499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x6b37171b9b499a57184668785641132301 0 [(89,0xab,0x599b6a3717491a9a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(19,16,16,false,[]),(22,5,7,false,[1,5]),(25,16,16,false,[1]),(26,5,7,false,[1,5]),(35,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[2]),(42,2,3,false,[2]),(54,21,23,true,[6]),(57,4,9,false,[3]),(58,4,27,true,[10]),(105,4,9,false,[6]),(106,25,26,true,[10]),(154,0,1,false,[0])]
    (by decide +kernel) ⟨s75,trivial⟩

theorem s214 : Excludes 12 6 26 0x397b19599b499a57184668785641132301 :=
  ChargeStep.useChild 0x397b19599b499a57184668785641132301 0x41b160b6a6a9869552756486876542203210 0x9a8b7a5b4a35271803 1 (by decide +kernel) (MirrorLayer.mirror 0x141b066b6a9a685925574668785624022301 0x41b160b6a6a9869552756486876542203210 s111 (by decide +kernel))

theorem s215 : Excludes 12 6 26 0x39ab19599b499a57184668785641132301 :=
  ChargeStep.useChild 0x39ab19599b499a57184668785641132301 0x64b160b6a6a9869552756486876542203210 0xab9b695b4a35231801 1 (by decide +kernel) (MirrorLayer.mirror 0x461b066b6a9a685925574668785624022301 0x64b160b6a6a9869552756486876542203210 s108 (by decide +kernel))

theorem s216 : Excludes 12 6 26 0x3bab19599b499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x3bab19599b499a57184668785641132301 0 [(1,0x0,0x13bab19599b499a57184668785641132301),(18,0x1202,0x13bab19599b499a57184668785641132301),(57,0x9a674515,0x3b6a5b1519491a9a57184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(19,16,5,false,[]),(22,4,5,false,[1]),(23,16,5,false,[1]),(26,4,5,false,[]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,25,true,[6]),(55,16,25,true,[7]),(58,16,16,false,[]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,25,26,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s81,s81,s78,trivial⟩

theorem s217 : Excludes 12 6 26 0x35393a7aab499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x35393a7aab499a57184668785641132301 0 [(21,0x0,0x1535393a7aab499a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(18,16,21,false,[]),(22,21,23,true,[6]),(25,16,4,true,[9]),(37,16,21,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(86,4,9,false,[]),(89,16,16,false,[]),(105,21,22,true,[9])]
    (by decide +kernel) ⟨s82,trivial⟩

theorem s218 : Excludes 12 6 26 0x353aab4739799a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x353aab4739799a57184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(18,16,21,false,[]),(21,5,11,false,[1]),(22,21,23,true,[6]),(23,16,18,false,[]),(26,16,4,true,[10]),(37,16,21,false,[2]),(38,2,3,false,[2]),(39,16,4,false,[2]),(42,2,3,false,[2]),(86,16,11,false,[]),(87,16,18,false,[5]),(90,16,16,false,[]),(103,16,9,false,[]),(106,21,22,true,[10]),(122,16,4,false,[])]
    (by decide +kernel) trivial

theorem s219 : Excludes 12 6 26 0x15133b7b477a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x15133b7b477a9a57184668785641132301 0 [(58,0x0,0x3a15133b7b477a9a57184668785641132301),(89,0x0,0x5915133b7b477a9a57184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(35,16,21,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(41,2,3,false,[2]),(53,16,18,false,[]),(54,16,21,true,[6]),(55,16,16,false,[]),(57,16,27,true,[9]),(86,21,23,true,[6]),(87,16,18,false,[]),(103,5,6,false,[6]),(105,21,23,true,[9]),(121,16,18,false,[7])]
    (by decide +kernel) ⟨s83,s84,trivial⟩

theorem s220 : Excludes 12 6 26 0x35393b7b477a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x35393b7b477a9a57184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(18,16,21,false,[]),(21,5,9,false,[1]),(22,21,23,true,[6]),(23,16,18,false,[]),(25,16,27,true,[9]),(37,16,21,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(41,2,3,false,[2]),(86,16,9,false,[]),(87,16,18,false,[5]),(89,16,5,false,[]),(103,5,6,false,[6]),(105,16,27,true,[9]),(121,16,16,false,[])]
    (by decide +kernel) trivial

theorem s221 : Excludes 12 6 26 0x3b796b6a15491a9a184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b796b6a15491a9a184668785641132301 0 [(23,0x57,0x3b6b6a1519491a9a57184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(53,16,21,true,[5]),(54,16,16,false,[]),(57,25,26,true,[9]),(86,5,11,false,[1,5]),(89,25,26,true,[9]),(105,5,11,false,[1,6])]
    (by decide +kernel) ⟨s79,trivial⟩

theorem s222 : Excludes 12 6 26 0x15191b1a7a9a4557384668785641132301 :=
  LayerReplay.replay validSix complete 0x15191b1a7a9a4557384668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,16,25,false,[]),(53,16,9,false,[]),(54,16,4,false,[]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,16,16,true,[11]),(86,16,9,false,[]),(87,16,18,false,[5]),(89,16,9,false,[5]),(91,4,5,false,[]),(103,5,7,false,[6]),(105,21,23,true,[9]),(107,16,18,true,[11]),(121,5,7,false,[7]),(123,16,18,false,[]),(155,16,18,false,[])]
    (by decide +kernel) trivial

theorem s223 : Excludes 12 6 26 0x353b1a3a7a473979574668785641132301 :=
  LayerReplay.replay validSix complete 0x353b1a3a7a473979574668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(11,0,1,false,[0]),(18,16,25,false,[]),(21,16,18,false,[]),(22,21,23,true,[6,8]),(23,16,18,false,[]),(27,16,25,true,[11]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(43,2,3,false,[2]),(86,21,23,true,[6,8]),(87,16,18,false,[5]),(91,16,5,false,[]),(103,4,9,false,[6]),(107,21,23,true,[8,11]),(123,16,4,false,[])]
    (by decide +kernel) trivial

theorem s224 : Excludes 12 6 26 0x26696b6a9a684a04494668785624022301 :=
  LayerReplay.replay validSix complete 0x26696b6a9a684a04494668785624022301 1 [(27,0xab9b7b69564a3a2a1508,0x50b55131a3a7547591816486876514313210),(59,0x9b7b695645352a1208,0x50b55131a3a7547591816486876514313210)] [] [(19,16,17,true,[3]),(20,0,9,false,[1]),(21,5,6,false,[1]),(22,2,11,false,[]),(23,7,8,false,[1]),(25,16,17,true,[9]),(52,0,9,false,[3]),(53,5,6,false,[3]),(54,0,11,false,[]),(55,7,8,false,[3]),(57,18,19,true,[9]),(69,0,9,false,[4]),(70,0,9,false,[4]),(71,0,9,false,[4]),(73,0,0,false,[]),(75,0,0,false,[]),(86,5,6,false,[5]),(87,5,6,false,[5]),(89,5,6,false,[5]),(91,20,23,false,[]),(103,7,8,false,[6]),(105,0,2,false,[]),(107,0,2,false,[]),(121,7,8,false,[7]),(123,20,21,false,[]),(155,0,9,false,[4])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x55b15133a7a455719184668785641132301 0x50b55131a3a7547591816486876514313210 s59 (by decide +kernel),MirrorLayer.mirror 0x55b15133a7a455719184668785641132301 0x50b55131a3a7547591816486876514313210 s59 (by decide +kernel),trivial⟩

theorem s225 : Excludes 12 6 26 0x757a19696bab5925574668785624022301 :=
  LayerReplay.replay validSix complete 0x757a19696bab5925574668785624022301 0 [] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,16,17,false,[]),(22,16,17,false,[]),(26,21,22,true,[8,10]),(52,5,6,false,[3]),(53,9,10,false,[3]),(54,10,11,false,[3]),(58,18,19,true,[10]),(69,4,5,false,[4]),(70,5,6,false,[4]),(74,5,6,false,[4]),(86,9,10,false,[5]),(90,0,2,false,[0]),(106,10,11,false,[6])]
    (by decide +kernel) trivial

theorem s226 : Excludes 12 6 26 0x6a9a49099b24499a684668785624022301 :=
  LayerReplay.replay validSix complete 0x6a9a49099b24499a684668785624022301 1 [(69,0xab7a6a5a4b3a2a1808,0x74b6b3b7a3a5415191816486876514313210),(71,0xab7a564b3a2a1808,0x74b6b3b7a3a5415191816486876514313210)] [] [(19,16,17,true,[3]),(20,0,0,false,[1]),(21,5,6,false,[1]),(22,16,17,true,[6]),(23,7,8,false,[1]),(25,9,10,false,[1]),(27,16,17,true,[11]),(52,0,2,false,[3]),(53,5,6,false,[3]),(54,18,19,true,[6]),(55,7,8,false,[3]),(57,9,10,false,[3]),(59,0,20,true,[11]),(70,0,2,false,[]),(73,0,2,false,[]),(75,0,0,false,[]),(86,20,25,false,[]),(87,5,6,false,[5]),(89,4,9,false,[4,5]),(91,20,23,false,[]),(103,20,25,false,[]),(105,20,21,false,[]),(107,0,20,true,[11]),(121,4,9,false,[4,7]),(123,20,21,false,[]),(155,0,2,false,[])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x476b3b7b3a5a141519184668785641132301 0x74b6b3b7a3a5415191816486876514313210 s46 (by decide +kernel),MirrorLayer.mirror 0x476b3b7b3a5a141519184668785641132301 0x74b6b3b7a3a5415191816486876514313210 s46 (by decide +kernel),trivial⟩

theorem s227 : Excludes 12 6 26 0x6b6a7a055725599a684668785624022301 :=
  LayerReplay.replay validSix complete 0x6b6a7a055725599a684668785624022301 1 [(27,0x0,0x1b6b6a7a055725599a684668785624022301),(59,0x13,0x1b6b6a7a055725599a684668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,0,2,false,[1]),(22,9,11,false,[1]),(23,9,10,false,[1]),(25,16,17,true,[9]),(52,5,6,false,[3]),(53,0,2,false,[3]),(54,9,11,false,[3]),(55,9,10,false,[3]),(57,18,19,true,[9]),(69,0,2,false,[4]),(70,5,6,false,[4]),(71,4,7,false,[4]),(73,5,6,false,[4]),(75,0,5,false,[]),(86,0,2,false,[5]),(87,0,2,false,[]),(89,0,2,false,[]),(91,0,0,false,[]),(103,9,10,false,[6]),(105,9,11,false,[6]),(121,4,7,false,[]),(123,0,9,false,[]),(155,0,0,true,[11])]
    (by decide +kernel) ⟨s92,s92,trivial⟩

theorem s228 : Excludes 12 6 26 0x66b6a7a5725599a684668785624022301 :=
  ChargeStep.useChild 0x66b6a7a5725599a684668785624022301 0x1b066b6a7a5725599a684668785624022301 0x0 27 (by decide +kernel) (s93)

theorem s229 : Excludes 12 6 26 0x6a9a59099b25599a684668785624022301 :=
  LayerReplay.replay validSix complete 0x6a9a59099b25599a684668785624022301 1 [(69,0xab7a6a5a4b3a2a1808,0x74b6b3b7a3a5415191816486876514313210),(87,0x9a7b6a,0x79565798077b277a79486889672445022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,0,20,false,[1]),(22,16,17,true,[6]),(23,7,8,false,[1,4]),(25,9,10,false,[1]),(27,16,17,true,[11]),(52,5,6,false,[3]),(53,0,5,false,[]),(54,18,19,true,[6]),(55,7,8,false,[3,4]),(57,9,10,false,[3]),(59,18,19,true,[11]),(70,0,25,false,[]),(71,20,21,false,[]),(73,4,5,false,[4,5]),(75,5,6,false,[4]),(86,0,5,false,[5]),(89,0,2,false,[]),(91,0,0,false,[]),(103,20,25,false,[]),(105,20,21,false,[]),(107,0,25,true,[11]),(121,20,21,false,[7]),(123,7,8,false,[4,7]),(155,0,2,false,[])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x476b3b7b3a5a141519184668785641132301 0x74b6b3b7a3a5415191816486876514313210 s46 (by decide +kernel),s101,trivial⟩

theorem s230 : Excludes 12 6 26 0x984549099b24a6499a4668785624022301 :=
  LayerReplay.replay validSix complete 0x984549099b24a6499a4668785624022301 1 [(89,0xab9b8a68564b362a1408,0x31b160b6a6a9869552756486876542203210),(90,0xab9a8a78685b4b362a1508,0x41b160b6a6a9869552756486876542203210),(154,0x9b8a68564b362a1508,0x41b160b6a6a9869552756486876542203210)] [] [(19,16,17,true,[3]),(21,16,17,true,[5]),(23,7,8,false,[1]),(25,16,17,true,[9]),(26,16,17,true,[10]),(27,16,17,true,[11]),(53,18,19,true,[5]),(55,7,8,false,[3]),(57,18,19,true,[9]),(58,18,19,true,[10]),(59,0,20,true,[11]),(87,5,6,false,[5]),(91,4,27,true,[11]),(121,7,8,false,[7]),(122,7,8,false,[7]),(123,20,21,false,[]),(155,0,2,false,[]),(171,4,27,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x131b066b6a9a685925574668785624022301 0x31b160b6a6a9869552756486876542203210 s107 (by decide +kernel),MirrorLayer.mirror 0x141b066b6a9a685925574668785624022301 0x41b160b6a6a9869552756486876542203210 s111 (by decide +kernel),MirrorLayer.mirror 0x141b066b6a9a685925574668785624022301 0x41b160b6a6a9869552756486876542203210 s111 (by decide +kernel),trivial⟩

theorem s231 : Excludes 12 6 26 0x8a9a49099b24a6499a4668785624022301 :=
  LayerReplay.replay validSix complete 0x8a9a49099b24a6499a4668785624022301 1 [(69,0x9a8a7b685b45,0x79565798077b277a79486889672445022301),(71,0x9a8a7b6845,0x79565798077b277a79486889672445022301)] [] [(19,16,17,true,[3]),(20,0,0,false,[1]),(21,5,6,false,[1]),(23,7,8,false,[1]),(24,16,17,true,[8]),(25,9,10,false,[1]),(27,16,17,true,[11]),(52,0,2,false,[3]),(53,5,6,false,[3]),(55,7,8,false,[3]),(56,18,19,true,[8]),(57,9,10,false,[3]),(59,0,20,true,[11]),(72,0,2,false,[]),(73,0,2,false,[]),(75,0,0,false,[]),(87,5,6,false,[5]),(88,20,25,false,[]),(89,4,9,false,[4,5]),(91,20,23,false,[]),(120,20,25,false,[]),(121,4,9,false,[4,7]),(123,20,21,false,[]),(137,0,21,false,[]),(139,0,20,true,[11]),(155,0,2,false,[])]
    (by decide +kernel) ⟨s101,s101,trivial⟩

theorem s232 : Excludes 12 6 26 0x8b8a9a099b24a6499a4668785624022301 :=
  ChargeStep.useChild 0x8b8a9a099b24a6499a4668785624022301 0x3b15176b456a1a599a184668785641132301 0x8968574539241701 27 (by decide +kernel) (s86)

theorem s233 : Excludes 12 6 26 0x984559099ba625599a4668785624022301 :=
  LayerReplay.replay validSix complete 0x984559099ba625599a4668785624022301 1 [(89,0x9b8a78685b4b362a1508,0x41b160b6a6a9869552756486876542203210),(90,0xab9a8a78685b4b362a1508,0x41b160b6a6a9869552756486876542203210),(121,0xab9a8a7b68564b362a1508,0x41b160b6a6a9869552756486876542203210),(122,0x9b8a7b68564b362a1508,0x41b160b6a6a9869552756486876542203210),(154,0x9b8a68564b362a1508,0x41b160b6a6a9869552756486876542203210)] [] [(19,16,17,true,[3]),(21,16,17,true,[5]),(23,16,17,true,[7]),(25,16,17,true,[9]),(26,16,17,true,[10]),(27,16,17,true,[11]),(53,18,19,true,[5]),(55,18,19,true,[7]),(57,18,19,true,[9]),(58,18,19,true,[10]),(59,18,19,true,[11]),(87,20,21,false,[]),(91,21,22,true,[11]),(123,21,22,true,[11]),(155,0,2,false,[]),(171,21,22,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x141b066b6a9a685925574668785624022301 0x41b160b6a6a9869552756486876542203210 s111 (by decide +kernel),MirrorLayer.mirror 0x141b066b6a9a685925574668785624022301 0x41b160b6a6a9869552756486876542203210 s111 (by decide +kernel),MirrorLayer.mirror 0x141b066b6a9a685925574668785624022301 0x41b160b6a6a9869552756486876542203210 s111 (by decide +kernel),MirrorLayer.mirror 0x141b066b6a9a685925574668785624022301 0x41b160b6a6a9869552756486876542203210 s111 (by decide +kernel),MirrorLayer.mirror 0x141b066b6a9a685925574668785624022301 0x41b160b6a6a9869552756486876542203210 s111 (by decide +kernel),trivial⟩

theorem s234 : Excludes 12 6 26 0x8bab5b25690779599a4668785624022301 :=
  LayerReplay.replay validSix complete 0x8bab5b25690779599a4668785624022301 1 [] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,2,5,false,[]),(22,16,17,true,[6]),(23,0,7,false,[1]),(24,16,17,true,[8]),(26,9,10,false,[1]),(52,5,6,false,[3]),(53,0,5,false,[]),(54,18,19,true,[6]),(55,0,7,false,[3]),(56,0,5,true,[8]),(58,9,10,false,[3]),(69,0,2,false,[4]),(70,5,6,false,[4]),(71,0,7,false,[4]),(72,0,25,false,[]),(74,5,6,false,[4]),(86,4,5,false,[5]),(87,0,0,false,[5]),(88,0,2,false,[]),(90,0,2,false,[]),(103,0,20,false,[]),(104,9,27,false,[]),(106,9,10,false,[6]),(120,0,5,false,[]),(122,0,7,false,[7]),(138,0,21,false,[])]
    (by decide +kernel) trivial

theorem s235 : Excludes 12 6 26 0x8a6a066b256979599a4668785624022301 :=
  LayerReplay.replay validSix complete 0x8a6a066b256979599a4668785624022301 1 [] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,2,5,false,[]),(22,0,11,false,[1]),(24,16,17,true,[8]),(27,16,17,true,[11]),(52,5,6,false,[3]),(53,0,5,false,[]),(54,0,11,false,[3]),(56,0,5,true,[8]),(59,0,0,true,[11]),(69,5,6,false,[4]),(70,0,11,false,[4]),(72,0,25,false,[]),(75,5,6,false,[4]),(86,0,9,false,[5]),(88,0,2,false,[]),(91,21,22,true,[11]),(104,0,21,false,[]),(107,0,0,false,[]),(139,0,2,true,[11])]
    (by decide +kernel) trivial

theorem s236 : Excludes 12 6 26 0x675057453a5a1519184668785641132301 :=
  early validSix 0x675057453a5a1519184668785641132301 0x5057453a5a1519184668785641132301 0 (103,21,23,true,[7]) (by decide +kernel)

theorem s237 : Excludes 12 6 26 0xaab343a37175719184668785641132301 :=
  early validSix 0xaab343a37175719184668785641132301 0xab343a37175719184668785641132301 0 (10,0,1,false,[0]) (by decide +kernel)

theorem s238 : Excludes 12 6 26 0x399b3b3a7a455719184668785641132301 :=
  early validSix 0x399b3b3a7a455719184668785641132301 0x9b3b3a7a455719184668785641132301 0 (57,20,21,false,[]) (by decide +kernel)

theorem s239 : Excludes 12 6 26 0x5901166b6a491a9a184668785641132301 :=
  early validSix 0x5901166b6a491a9a184668785641132301 0x1166b6a491a9a184668785641132301 0 (89,5,11,false,[5]) (by decide +kernel)

theorem s240 : Excludes 12 6 26 0x1635373b9b59499a184668785641132301 :=
  early validSix 0x1635373b9b59499a184668785641132301 0x35373b9b59499a184668785641132301 0 (22,21,23,true,[6]) (by decide +kernel)

theorem s241 : Excludes 12 6 26 0x193b6b456a1a599a184668785641132301 :=
  early validSix 0x193b6b456a1a599a184668785641132301 0x3b6b456a1a599a184668785641132301 0 (25,25,26,true,[9]) (by decide +kernel)

theorem s242 : Excludes 12 6 26 0x367079493b9b599a184668785641132301 :=
  early validSix 0x367079493b9b599a184668785641132301 0x7079493b9b599a184668785641132301 0 (54,21,23,true,[6]) (by decide +kernel)

theorem s243 : Excludes 12 6 26 0x591b6b6a9a684a04494668785624022301 :=
  early validSix 0x591b6b6a9a684a04494668785624022301 0x1b6b6a9a684a04494668785624022301 0 (89,5,6,false,[5]) (by decide +kernel)

theorem s244 : Excludes 12 6 26 0x151b6b6a9a684a04494668785624022301 :=
  early validSix 0x151b6b6a9a684a04494668785624022301 0x1b6b6a9a684a04494668785624022301 0 (21,5,6,false,[1]) (by decide +kernel)

theorem s245 : Excludes 12 6 26 0x1319696bab684a04494668785624022301 :=
  early validSix 0x1319696bab684a04494668785624022301 0x19696bab684a04494668785624022301 0 (19,16,17,true,[3]) (by decide +kernel)

theorem s246 : Excludes 12 6 26 0x191b9b24b64aab04494668785624022301 :=
  early validSix 0x191b9b24b64aab04494668785624022301 0x1b9b24b64aab04494668785624022301 0 (25,16,17,false,[]) (by decide +kernel)

theorem s247 : Excludes 12 6 26 0x491b9b24b64aab04494668785624022301 :=
  early validSix 0x491b9b24b64aab04494668785624022301 0x1b9b24b64aab04494668785624022301 0 (73,0,2,false,[]) (by decide +kernel)

theorem s248 : Excludes 12 6 26 0x5a244619696bab04494668785624022301 :=
  early validSix 0x5a244619696bab04494668785624022301 0x244619696bab04494668785624022301 0 (90,5,6,false,[5]) (by decide +kernel)

theorem s249 : Excludes 12 6 26 0x5968244a1b9bab04494668785624022301 :=
  early validSix 0x5968244a1b9bab04494668785624022301 0x68244a1b9bab04494668785624022301 0 (89,5,6,false,[5]) (by decide +kernel)

theorem s250 : Excludes 12 6 26 0x5b6979077a685925574668785624022301 :=
  early validSix 0x5b6979077a685925574668785624022301 0x6979077a685925574668785624022301 0 (91,4,5,false,[5]) (by decide +kernel)

theorem s251 : Excludes 12 6 26 0x7b6979077a685925574668785624022301 :=
  early validSix 0x7b6979077a685925574668785624022301 0x6979077a685925574668785624022301 0 (123,0,10,false,[7]) (by decide +kernel)

theorem s252 : Excludes 12 6 26 0x79577b077a685925574668785624022301 :=
  early validSix 0x79577b077a685925574668785624022301 0x577b077a685925574668785624022301 0 (121,0,10,false,[]) (by decide +kernel)

theorem s253 : Excludes 12 6 26 0x7b577b077a685925574668785624022301 :=
  early validSix 0x7b577b077a685925574668785624022301 0x577b077a685925574668785624022301 0 (123,4,5,false,[]) (by decide +kernel)

theorem s254 : Excludes 12 6 26 0x3719696a077a5925574668785624022301 :=
  early validSix 0x3719696a077a5925574668785624022301 0x19696a077a5925574668785624022301 0 (55,5,7,false,[]) (by decide +kernel)

theorem s255 : Excludes 12 6 26 0x3b19696a077a5925574668785624022301 :=
  early validSix 0x3b19696a077a5925574668785624022301 0x19696a077a5925574668785624022301 0 (59,18,19,true,[11]) (by decide +kernel)

theorem s256 : Excludes 12 6 26 0x7b89796a077a5925574668785624022301 :=
  early validSix 0x7b89796a077a5925574668785624022301 0x89796a077a5925574668785624022301 0 (123,0,10,false,[7]) (by decide +kernel)

theorem s257 : Excludes 12 6 26 0x796a7a5707796825574668785624022301 :=
  early validSix 0x796a7a5707796825574668785624022301 0x6a7a5707796825574668785624022301 0 (121,0,2,false,[]) (by decide +kernel)

theorem s258 : Excludes 12 6 26 0x9b6a7a5707796825574668785624022301 :=
  early validSix 0x9b6a7a5707796825574668785624022301 0x6a7a5707796825574668785624022301 0 (155,21,22,true,[11]) (by decide +kernel)

theorem s259 : Excludes 12 6 26 0x5a455aab07796825574668785624022301 :=
  early validSix 0x5a455aab07796825574668785624022301 0x455aab07796825574668785624022301 0 (90,5,6,false,[]) (by decide +kernel)

theorem s260 : Excludes 12 6 26 0x57455aab07796825574668785624022301 :=
  early validSix 0x57455aab07796825574668785624022301 0x455aab07796825574668785624022301 0 (87,5,6,false,[5]) (by decide +kernel)

theorem s261 : Excludes 12 6 26 0xab575aab07796825574668785624022301 :=
  early validSix 0xab575aab07796825574668785624022301 0x575aab07796825574668785624022301 0 (171,4,5,false,[]) (by decide +kernel)

theorem s262 : Excludes 12 6 26 0x1a757aab07796825574668785624022301 :=
  early validSix 0x1a757aab07796825574668785624022301 0x757aab07796825574668785624022301 0 (26,9,10,false,[]) (by decide +kernel)

theorem s263 : Excludes 12 6 26 0x676bab05599a6825574668785624022301 :=
  early validSix 0x676bab05599a6825574668785624022301 0x6bab05599a6825574668785624022301 0 (103,20,25,false,[]) (by decide +kernel)

theorem s264 : Excludes 12 6 26 0x5a6b9b45599a6825574668785624022301 :=
  early validSix 0x5a6b9b45599a6825574668785624022301 0x6b9b45599a6825574668785624022301 0 (90,5,6,false,[]) (by decide +kernel)

theorem s265 : Excludes 12 6 26 0x566b9b45599a6825574668785624022301 :=
  early validSix 0x566b9b45599a6825574668785624022301 0x6b9b45599a6825574668785624022301 0 (86,21,27,false,[]) (by decide +kernel)

theorem s266 : Excludes 12 6 26 0x696bab45599a6825574668785624022301 :=
  early validSix 0x696bab45599a6825574668785624022301 0x6bab45599a6825574668785624022301 0 (105,20,25,true,[9]) (by decide +kernel)

theorem s267 : Excludes 12 6 26 0x6b455aab69077925574668785624022301 :=
  early validSix 0x6b455aab69077925574668785624022301 0x455aab69077925574668785624022301 0 (107,0,2,true,[11]) (by decide +kernel)

theorem s268 : Excludes 12 6 26 0x5a8b9b45a6599a25574668785624022301 :=
  early validSix 0x5a8b9b45a6599a25574668785624022301 0x8b9b45a6599a25574668785624022301 0 (90,5,6,false,[]) (by decide +kernel)

theorem s269 : Excludes 12 6 26 0x578b06676b6a9a25574668785624022301 :=
  early validSix 0x578b06676b6a9a25574668785624022301 0x8b06676b6a9a25574668785624022301 0 (87,0,2,false,[]) (by decide +kernel)

theorem s270 : Excludes 12 6 26 0x1a25477aab077968574668785624022301 :=
  early validSix 0x1a25477aab077968574668785624022301 0x25477aab077968574668785624022301 0 (26,9,10,false,[]) (by decide +kernel)

theorem s271 : Excludes 12 6 26 0x7927796b9bab6805594668785624022301 :=
  early validSix 0x7927796b9bab6805594668785624022301 0x27796b9bab6805594668785624022301 0 (121,0,2,false,[]) (by decide +kernel)

theorem s272 : Excludes 12 6 26 0x361906696bab499a684668785624022301 :=
  early validSix 0x361906696bab499a684668785624022301 0x1906696bab499a684668785624022301 0 (54,18,19,true,[6]) (by decide +kernel)

theorem s273 : Excludes 12 6 26 0x488a9a099b24a6499a4668785624022301 :=
  early validSix 0x488a9a099b24a6499a4668785624022301 0x8a9a099b24a6499a4668785624022301 0 (72,0,2,false,[]) (by decide +kernel)

theorem s274 : Excludes 12 6 26 0x4808898a5aa625599a4668785624022301 :=
  early validSix 0x4808898a5aa625599a4668785624022301 0x8898a5aa625599a4668785624022301 0 (72,5,6,false,[4]) (by decide +kernel)

theorem s275 : Excludes 12 6 26 0x458a9a099ba625599a4668785624022301 :=
  early validSix 0x458a9a099ba625599a4668785624022301 0x8a9a099ba625599a4668785624022301 0 (69,5,6,false,[4]) (by decide +kernel)

theorem s276 : Excludes 12 6 26 0x56a8477b277a7906486889672445022301 :=
  early validSix 0x56a8477b277a7906486889672445022301 0xa8477b277a7906486889672445022301 0 (86,0,6,false,[5]) (by decide +kernel)

theorem s277 : Excludes 12 6 26 0x5618588a277a7906486889672445022301 :=
  early validSix 0x5618588a277a7906486889672445022301 0x18588a277a7906486889672445022301 0 (86,0,20,false,[]) (by decide +kernel)

theorem s278 : Excludes 12 6 26 0x191b6b6a9a684a04494668785624022301 :=
  Frontier.carry false 0x361906696bab499a684668785624022301 0 0x9a7a6713 0x191b6b6a9a684a04494668785624022301 (early validSix 0x361906696bab499a684668785624022301 0x1906696bab499a684668785624022301 0 (54,18,19,true,[6]) (by decide +kernel)) (by decide +kernel)

theorem s279 : Excludes 12 6 26 0x898b6a4b24499a04494668785624022301 :=
  Frontier.carry false 0x196b9b45599a6825574668785624022301 0 0x8a6a463a241602 0x898b6a4b24499a04494668785624022301 (early validSix 0x196b9b45599a6825574668785624022301 0x6b9b45599a6825574668785624022301 0 (25,9,11,false,[1]) (by decide +kernel)) (by decide +kernel)

theorem s280 : Excludes 12 6 26 0x69898b4b24499a04494668785624022301 :=
  Frontier.carry false 0x675057453a5a1519184668785641132301 0 0xab897b695b4b3b251304 0x69898b4b24499a04494668785624022301 (early validSix 0x675057453a5a1519184668785641132301 0x5057453a5a1519184668785641132301 0 (103,21,23,true,[7]) (by decide +kernel)) (by decide +kernel)

theorem s281 : Excludes 12 6 26 0x696bab599b9a6805574668785624022301 :=
  Frontier.carry false 0x898b6b599b6a9a05574668785624022301 0 0x8a68 0x696bab599b9a6805574668785624022301 (early validSix 0x898b6b599b6a9a05574668785624022301 0x8b6b599b6a9a05574668785624022301 0 (137,21,25,true,[9]) (by decide +kernel)) (by decide +kernel)

theorem s282 : Excludes 12 6 26 0x66b19696a7a5925574668785624022301 :=
  Frontier.carry false 0x793a1519491a9a57184668785641132301 0 0x896b5b4536241b01 0x66b19696a7a5925574668785624022301 (early validSix 0x793a1519491a9a57184668785641132301 0x3a1519491a9a57184668785641132301 0 (121,25,26,true,[9]) (by decide +kernel)) (by decide +kernel)

theorem s283 : Excludes 12 6 26 0x89066b696a7a5925574668785624022301 :=
  Frontier.carry false 0x131b9b45b64aab04494668785624022301 0 0xab8a7967493a2419 0x89066b696a7a5925574668785624022301 (early validSix 0x131b9b45b64aab04494668785624022301 0x1b9b45b64aab04494668785624022301 0 (19,16,17,true,[3]) (by decide +kernel)) (by decide +kernel)

theorem s284 : Excludes 12 6 26 0x7896b696a7a5925574668785624022301 :=
  Frontier.carry false 0x131b9b45b64aab04494668785624022301 0 0xab8a7967493a2419 0x7896b696a7a5925574668785624022301 (early validSix 0x131b9b45b64aab04494668785624022301 0x1b9b45b64aab04494668785624022301 0 (19,16,17,true,[3]) (by decide +kernel)) (by decide +kernel)

theorem s285 : Excludes 12 6 26 0x7b0789696a7a5925574668785624022301 :=
  Frontier.carry false 0x5a244619696bab04494668785624022301 0 0xab5747 0x7b0789696a7a5925574668785624022301 (early validSix 0x5a244619696bab04494668785624022301 0x244619696bab04494668785624022301 0 (90,5,6,false,[5]) (by decide +kernel)) (by decide +kernel)

theorem s286 : Excludes 12 6 26 0x1707791b9bab5925574668785624022301 :=
  Frontier.carry false 0x179b79077bab5925574668785624022301 0 0x0 0x1707791b9bab5925574668785624022301 (early validSix 0x179b79077bab5925574668785624022301 0x9b79077bab5925574668785624022301 0 (23,5,7,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s287 : Excludes 12 6 26 0x6bab7905599a6825574668785624022301 :=
  Frontier.carry false 0x5a8b9b45a6599a25574668785624022301 0 0x9a6857472402 0x6bab7905599a6825574668785624022301 (early validSix 0x5a8b9b45a6599a25574668785624022301 0x8b9b45a6599a25574668785624022301 0 (90,5,6,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s288 : Excludes 12 6 26 0x59055b45599a6825574668785624022301 :=
  Frontier.carry false 0x7ba8477b077a7926486889672445022301 0 0x9b7a6a57 0x59055b45599a6825574668785624022301 (early validSix 0x7ba8477b077a7926486889672445022301 0xa8477b077a7926486889672445022301 0 (123,6,8,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s289 : Excludes 12 6 26 0x5a055b45599a6825574668785624022301 :=
  Frontier.carry false 0x6b47897b277a7906486889672445022301 0 0xab896856 0x5a055b45599a6825574668785624022301 (early validSix 0x6b47897b277a7906486889672445022301 0x47897b277a7906486889672445022301 0 (107,0,6,false,[6]) (by decide +kernel)) (by decide +kernel)

theorem s290 : Excludes 12 6 26 0x577b0779599a6825574668785624022301 :=
  Frontier.carry false 0x17577b077a685925574668785624022301 0 0xab9a7a3a13 0x577b0779599a6825574668785624022301 (early validSix 0x17577b077a685925574668785624022301 0x577b077a685925574668785624022301 0 (23,16,17,true,[7]) (by decide +kernel)) (by decide +kernel)

theorem s291 : Excludes 12 6 26 0x455aab7a69077925574668785624022301 :=
  Frontier.carry false 0x56a8477b277a7906486889672445022301 0 0xab896a57 0x455aab7a69077925574668785624022301 (early validSix 0x56a8477b277a7906486889672445022301 0xa8477b277a7906486889672445022301 0 (86,0,6,false,[5]) (by decide +kernel)) (by decide +kernel)

theorem s292 : Excludes 12 6 26 0x45566b6a7a077925574668785624022301 :=
  Frontier.carry false 0x56a8477b277a7906486889672445022301 0 0x9a896b57 0x45566b6a7a077925574668785624022301 (early validSix 0x56a8477b277a7906486889672445022301 0xa8477b277a7906486889672445022301 0 (86,0,6,false,[5]) (by decide +kernel)) (by decide +kernel)

theorem s293 : Excludes 12 6 26 0x57566b6a7a077925574668785624022301 :=
  Frontier.carry false 0x7b577b077a685925574668785624022301 0 0x9a8969 0x57566b6a7a077925574668785624022301 (early validSix 0x7b577b077a685925574668785624022301 0x577b077a685925574668785624022301 0 (123,4,5,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s294 : Excludes 12 6 26 0x8a7a576bab077925574668785624022301 :=
  Frontier.carry false 0x615373b3b99594a9816486876514313210 0 0xab7868574a3b2b1808 0x8a7a576bab077925574668785624022301 (MirrorLayer.mirror 0x1635373b9b59499a184668785641132301 0x615373b3b99594a9816486876514313210 (early validSix 0x1635373b9b59499a184668785641132301 0x35373b9b59499a184668785641132301 0 (22,21,23,true,[6]) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem s295 : Excludes 12 6 26 0x8bab57b65aab7925574668785624022301 :=
  Frontier.carry false 0x5a8b9b45a6599a25574668785624022301 0 0x9a5747 0x8bab57b65aab7925574668785624022301 (early validSix 0x5a8b9b45a6599a25574668785624022301 0x8b9b45a6599a25574668785624022301 0 (90,5,6,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s296 : Excludes 12 6 26 0x8b8a9a05a6599a25574668785624022301 :=
  Frontier.carry false 0x6a6b9b45599a6825574668785624022301 0 0xab68452402 0x8b8a9a05a6599a25574668785624022301 (early validSix 0x6a6b9b45599a6825574668785624022301 0x6b9b45599a6825574668785624022301 0 (106,21,27,true,[10]) (by decide +kernel)) (by decide +kernel)

theorem s297 : Excludes 12 6 26 0x59055b45a6599a25574668785624022301 :=
  Frontier.carry false 0x31916096b6ba94a9866486876542203210 0 0x9b8b7868574b37291508 0x59055b45a6599a25574668785624022301 (MirrorLayer.mirror 0x131906696bab499a684668785624022301 0x31916096b6ba94a9866486876542203210 (early validSix 0x131906696bab499a684668785624022301 0x1906696bab499a684668785624022301 0 (19,16,17,true,[3]) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem s298 : Excludes 12 6 26 0x588b8a9aa6599a25574668785624022301 :=
  Frontier.carry false 0x6a6b9b45599a6825574668785624022301 0 0xab6845 0x588b8a9aa6599a25574668785624022301 (early validSix 0x6a6b9b45599a6825574668785624022301 0x6b9b45599a6825574668785624022301 0 (106,21,27,true,[10]) (by decide +kernel)) (by decide +kernel)

theorem s299 : Excludes 12 6 26 0x18588b696b6a9a25574668785624022301 :=
  Frontier.carry false 0x571906696bab499a684668785624022301 0 0x9a7a6a5a4a362404 0x18588b696b6a9a25574668785624022301 (early validSix 0x571906696bab499a684668785624022301 0x1906696bab499a684668785624022301 0 (87,5,6,false,[4,5]) (by decide +kernel)) (by decide +kernel)

theorem s300 : Excludes 12 6 26 0x56588b696b6a9a25574668785624022301 :=
  Frontier.carry false 0x696bab45599a6825574668785624022301 0 0x9a8945 0x56588b696b6a9a25574668785624022301 (early validSix 0x696bab45599a6825574668785624022301 0x6bab45599a6825574668785624022301 0 (105,20,25,true,[9]) (by decide +kernel)) (by decide +kernel)

theorem s301 : Excludes 12 6 26 0x5756066b69799a25574668785624022301 :=
  Frontier.carry false 0x5031b3b6a694a1a9816486876514313210 0 0x9b795b45392a1708 0x5756066b69799a25574668785624022301 (MirrorLayer.mirror 0x5133b6b6a491a9a184668785641132301 0x5031b3b6a694a1a9816486876514313210 (early validSix 0x5133b6b6a491a9a184668785641132301 0x133b6b6a491a9a184668785641132301 0 (5,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem s302 : Excludes 12 6 26 0x5a25477aab077968574668785624022301 :=
  Frontier.carry false 0x4ba8565b055a5726486889672445022301 0 0xab9a67453913 0x5a25477aab077968574668785624022301 (early validSix 0x4ba8565b055a5726486889672445022301 0xa8565b055a5726486889672445022301 0 (75,6,8,false,[4]) (by decide +kernel)) (by decide +kernel)

theorem s303 : Excludes 12 6 26 0x5b25477aab077968574668785624022301 :=
  Frontier.carry false 0x1596477aab077925574668785624022301 0 0x9b68593913 0x5b25477aab077968574668785624022301 (early validSix 0x1596477aab077925574668785624022301 0x96477aab077925574668785624022301 0 (21,2,5,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s304 : Excludes 12 6 26 0x6b7b599b077a9a68574668785624022301 :=
  Frontier.carry false 0x5a1b9b45b64aab04494668785624022301 0 0x8a796a5949 0x6b7b599b077a9a68574668785624022301 (early validSix 0x5a1b9b45b64aab04494668785624022301 0x1b9b45b64aab04494668785624022301 0 (90,5,6,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s305 : Excludes 12 6 26 0x8b6b599b06676a9a574668785624022301 :=
  Frontier.carry false 0x7a1b9b45b64aab04494668785624022301 0 0x8a78675949 0x8b6b599b06676a9a574668785624022301 (early validSix 0x7a1b9b45b64aab04494668785624022301 0x1b9b45b64aab04494668785624022301 0 (122,7,8,false,[7]) (by decide +kernel)) (by decide +kernel)

theorem s306 : Excludes 12 6 26 0x7867077b599b6a9a574668785624022301 :=
  Frontier.carry false 0x5a1b9b45b64aab04494668785624022301 0 0xab9a897a695949 0x7867077b599b6a9a574668785624022301 (early validSix 0x5a1b9b45b64aab04494668785624022301 0x1b9b45b64aab04494668785624022301 0 (90,5,6,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s307 : Excludes 12 6 26 0x8b7b599b6a077a9a574668785624022301 :=
  Frontier.carry false 0x1599b3a7a499a57184668785641132301 0 0xab8b6b473b291604 0x8b7b599b6a077a9a574668785624022301 (early validSix 0x1599b3a7a499a57184668785641132301 0x599b3a7a499a57184668785641132301 0 (1,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s308 : Excludes 12 6 26 0x797867577a6bab05594668785624022301 :=
  Frontier.carry false 0x5a1b9b45b64aab04494668785624022301 0 0x89695949 0x797867577a6bab05594668785624022301 (early validSix 0x5a1b9b45b64aab04494668785624022301 0x1b9b45b64aab04494668785624022301 0 (90,5,6,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s309 : Excludes 12 6 26 0x6b099b7b27799a68594668785624022301 :=
  Frontier.carry false 0x5a8b099b4b24a6499a4668785624022301 0 0x6847 0x6b099b7b27799a68594668785624022301 (early validSix 0x5a8b099b4b24a6499a4668785624022301 0x8b099b4b24a6499a4668785624022301 0 (90,5,6,false,[5]) (by decide +kernel)) (by decide +kernel)

theorem s310 : Excludes 12 6 26 0x4779099b27799a68594668785624022301 :=
  Frontier.carry false 0x1456785b055a5726486889672445022301 0 0x9b675a453a13 0x4779099b27799a68594668785624022301 (early validSix 0x1456785b055a5726486889672445022301 0x56785b055a5726486889672445022301 0 (20,2,4,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s311 : Excludes 12 6 26 0x9a6b099b4b24499a684668785624022301 :=
  Frontier.carry false 0x9a6b099b5b25599a684668785624022301 0 0x45 0x9a6b099b4b24499a684668785624022301 (early validSix 0x9a6b099b5b25599a684668785624022301 0x6b099b5b25599a684668785624022301 0 (154,0,5,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s312 : Excludes 12 6 26 0x5a4549099b24499a684668785624022301 :=
  Frontier.carry false 0x1596477aab077925574668785624022301 0 0x9a68593b19 0x5a4549099b24499a684668785624022301 (early validSix 0x1596477aab077925574668785624022301 0x96477aab077925574668785624022301 0 (21,2,5,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s313 : Excludes 12 6 26 0x9b6a7a055725599a684668785624022301 :=
  Frontier.carry false 0x5a8b9b45a6599a25574668785624022301 0 0xab796857472402 0x9b6a7a055725599a684668785624022301 (early validSix 0x5a8b9b45a6599a25574668785624022301 0x8b9b45a6599a25574668785624022301 0 (90,5,6,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s314 : Excludes 12 6 26 0x1b6b6a7a5725599a684668785624022301 :=
  Frontier.carry false 0x59b343b3a5a1519184668785641132301 0 0x796959352319 0x1b6b6a7a5725599a684668785624022301 (early validSix 0x59b343b3a5a1519184668785641132301 0x9b343b3a5a1519184668785641132301 0 (5,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s315 : Excludes 12 6 26 0x99b6a7a5725599a684668785624022301 :=
  Frontier.carry false 0x54a8a9a4b1b9ba40946486876542203210 0 0xab9a8a6b5645372b150a 0x99b6a7a5725599a684668785624022301 (MirrorLayer.mirror 0x458a9a4a1b9bab04494668785624022301 0x54a8a9a4b1b9ba40946486876542203210 (charge validSix 0x458a9a4a1b9bab04494668785624022301 9 10 false 9 6 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem s316 : Excludes 12 6 26 0x599b6a7a5725599a684668785624022301 :=
  Frontier.carry false 0x5a8b9b45a6599a25574668785624022301 0 0xab79685747 0x599b6a7a5725599a684668785624022301 (early validSix 0x5a8b9b45a6599a25574668785624022301 0x8b9b45a6599a25574668785624022301 0 (90,5,6,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s317 : Excludes 12 6 26 0x6bab07795b25599a684668785624022301 :=
  Frontier.carry false 0x596b9b077a685925574668785624022301 0 0x9a 0x6bab07795b25599a684668785624022301 (early validSix 0x596b9b077a685925574668785624022301 0x6b9b077a685925574668785624022301 0 (89,4,5,false,[5]) (by decide +kernel)) (by decide +kernel)

theorem s318 : Excludes 12 6 26 0x5a4559099b25599a684668785624022301 :=
  Frontier.carry false 0x156a4559077a9a25574668785624022301 0 0x8a68563b16 0x5a4559099b25599a684668785624022301 (early validSix 0x156a4559077a9a25574668785624022301 0x6a4559077a9a25574668785624022301 0 (21,16,17,true,[5]) (by decide +kernel)) (by decide +kernel)

theorem s319 : Excludes 12 6 26 0x794559099b25599a684668785624022301 :=
  Frontier.carry false 0x156a4559077a9a25574668785624022301 0 0xab9b8a7b68573b13 0x794559099b25599a684668785624022301 (early validSix 0x156a4559077a9a25574668785624022301 0x6a4559077a9a25574668785624022301 0 (21,16,17,true,[5]) (by decide +kernel)) (by decide +kernel)

theorem s320 : Excludes 12 6 26 0x9a8b099b4b24a6499a4668785624022301 :=
  Frontier.carry false 0x17599b3a7a499a57184668785641132301 0 0xab9b8b796859493b251604 0x9a8b099b4b24a6499a4668785624022301 (early validSix 0x17599b3a7a499a57184668785641132301 0x599b3a7a499a57184668785641132301 0 (23,16,18,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s321 : Excludes 12 6 26 0x1b8b8a9a099ba6499a4668785624022301 :=
  Frontier.carry false 0x591b6b6a9a684a04494668785624022301 0 0x89685645 0x1b8b8a9a099ba6499a4668785624022301 (early validSix 0x591b6b6a9a684a04494668785624022301 0x1b6b6a9a684a04494668785624022301 0 (89,5,6,false,[5]) (by decide +kernel)) (by decide +kernel)

theorem s322 : Excludes 12 6 26 0x55b4557141a19184668785641132301 :=
  ChargeStep.useChild 0x55b4557141a19184668785641132301 0x984549099b24a6499a4668785624022301 0xab9b796757362512 19 (by decide +kernel) (s230)

theorem s323 : Excludes 12 6 26 0x3b5b4557141a19184668785641132301 :=
  ChargeStep.useChild 0x3b5b4557141a19184668785641132301 0x984549099b24a6499a4668785624022301 0x9b897967574735271505 5 (by decide +kernel) (s230)

theorem s324 : Excludes 12 6 26 0x7a5b4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x7a5b4557141a19184668785641132301 0 [(5,0x0,0x57a5b4557141a19184668785641132301),(37,0x1202,0x57a5b4557141a19184668785641132301),(58,0x0,0x3a7a5b4557141a19184668785641132301),(59,0x0,0x3b7a5b4557141a19184668785641132301)] [] [(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,5,7,false,[7]),(123,5,7,false,[7]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s140,s140,s141,s142,trivial⟩

theorem s325 : Excludes 12 6 26 0x7b5b4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x7b5b4557141a19184668785641132301 0 [(5,0x9b6b5b45362412,0x79577b077a685925574668785624022301),(37,0x9b6b5b45361404,0x79577b077a685925574668785624022301),(59,0x0,0x3b7b5b4557141a19184668785641132301)] [] [(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[]),(90,4,5,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,5,7,false,[7]),(122,5,7,false,[7]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s252,s252,s143,trivial⟩

theorem s326 : Excludes 12 6 26 0x3a7a4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7a4557141a19184668785641132301 0 [(91,0x0,0x3a7a5b4557141a19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,16,26,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,16,26,true,[11]),(86,16,9,false,[]),(87,5,7,false,[5]),(89,16,18,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,5,7,false,[7]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s141,trivial⟩

theorem s327 : Excludes 12 6 26 0x3b7b4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b7b4557141a19184668785641132301 0 [(53,0x0,0x353b7b4557141a19184668785641132301),(58,0x7a6956493b231801,0xb7969770a7869552756486876542203210)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(86,16,9,false,[]),(87,16,18,false,[5]),(89,16,18,false,[]),(90,4,5,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,5,7,false,[7]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s146,MirrorLayer.mirror 0x7b6979077a685925574668785624022301 0xb7969770a7869552756486876542203210 s251 (by decide +kernel),trivial⟩

theorem s328 : Excludes 12 6 26 0x3bab4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3bab4557141a19184668785641132301 0 [(122,0x0,0x7a3bab4557141a19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,4,5,false,[]),(54,16,26,true,[6]),(55,16,26,true,[7]),(57,16,18,true,[9]),(58,16,16,false,[]),(86,16,9,false,[]),(87,4,9,false,[]),(89,16,18,false,[]),(90,16,9,false,[5]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s147,trivial⟩

theorem s329 : Excludes 12 6 26 0x3a7aab57141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7aab57141a19184668785641132301 0 [(69,0x0,0x3a7aab4557141a19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(52,4,9,false,[3]),(54,21,23,true,[6]),(57,16,4,true,[9]),(70,16,9,false,[]),(105,20,21,true,[9])]
    (by decide +kernel) ⟨s148,trivial⟩

theorem s330 : Excludes 12 6 26 0x473a7a15571a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x473a7a15571a19184668785641132301 0 [(123,0xab8a6b584b36231a01,0x75b86076b6a6a952756486876542203210)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,9,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,16,false,[]),(54,16,26,true,[6]),(55,16,4,false,[]),(57,16,4,true,[9]),(59,16,26,true,[11]),(86,16,9,false,[]),(87,5,7,false,[5]),(89,16,18,false,[]),(91,5,9,false,[5]),(103,5,7,false,[]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x578b06676b6a9a25574668785624022301 0x75b86076b6a6a952756486876542203210 s269 (by decide +kernel),trivial⟩

theorem s331 : Excludes 12 6 26 0x473b7b15571a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x473b7b15571a19184668785641132301 0 [(58,0x897a6a584a3b231901,0xb79897a670a79552756486876542203210),(122,0x0,0x7a473b7b15571a19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,16,9,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,9,false,[]),(54,21,23,true,[6]),(55,16,4,false,[]),(57,16,4,true,[9]),(86,16,9,false,[]),(87,16,18,false,[5]),(89,16,18,false,[]),(90,16,5,false,[]),(103,5,7,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x7b89796a077a5925574668785624022301 0xb79897a670a79552756486876542203210 s256 (by decide +kernel),s150,trivial⟩

theorem s332 : Excludes 12 6 26 0x4a3bab15571a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x4a3bab15571a19184668785641132301 0 [(122,0x0,0x7a4a3bab15571a19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,16,9,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,5,false,[]),(54,16,26,true,[6]),(55,16,26,true,[7]),(57,16,18,true,[9]),(58,16,4,false,[]),(86,16,9,false,[]),(87,16,9,false,[]),(89,16,18,false,[]),(90,16,9,false,[5]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s152,trivial⟩

theorem s333 : Excludes 12 6 26 0x7a3bab15571a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x7a3bab15571a19184668785641132301 0 [(69,0x0,0x7a3bab4557141a19184668785641132301),(71,0x0,0x477a3bab15571a19184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(35,2,3,false,[2,4]),(37,16,9,false,[2]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(53,16,5,false,[]),(54,16,26,true,[6]),(57,16,18,true,[9]),(58,16,26,true,[10]),(86,16,9,false,[]),(89,16,18,false,[]),(90,16,9,false,[]),(105,20,21,true,[9]),(106,21,22,true,[10]),(154,16,21,true,[10])]
    (by decide +kernel) ⟨s147,s153,trivial⟩

theorem s334 : Excludes 12 6 26 0x3a7aab15571a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7aab15571a19184668785641132301 0 [(69,0x0,0x3a7aab4557141a19184668785641132301),(71,0x0,0x473a7aab15571a19184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(9,0,1,false,[0,4]),(35,2,3,false,[2,4]),(37,16,9,false,[2]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(53,16,9,false,[]),(54,21,23,true,[6]),(57,16,21,true,[9]),(86,16,9,false,[]),(89,16,18,false,[]),(105,20,21,true,[9])]
    (by decide +kernel) ⟨s148,s155,trivial⟩

theorem s335 : Excludes 12 6 26 0x3a7aab45571a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7aab45571a19184668785641132301 0 [(21,0x0,0x3a7aab4557141a19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(53,16,4,false,[]),(54,21,23,true,[6]),(57,16,4,true,[9]),(89,16,18,false,[]),(105,20,21,true,[9])]
    (by decide +kernel) ⟨s148,trivial⟩

theorem s336 : Excludes 12 6 26 0x3b7b477a571a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b7b477a571a19184668785641132301 0 [(21,0x0,0x3b7b477a15571a19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(41,16,21,false,[]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,20,21,true,[9]),(103,5,6,false,[5,6]),(105,20,21,true,[9]),(121,16,18,false,[])]
    (by decide +kernel) ⟨s149,trivial⟩

theorem s337 : Excludes 12 6 26 0x3a7a4aab571a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7a4aab571a19184668785641132301 0 [(21,0x0,0x3a7a4aab15571a19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(41,16,21,false,[]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(103,4,11,false,[6]),(105,20,21,true,[9]),(121,16,18,false,[])]
    (by decide +kernel) ⟨s154,trivial⟩

theorem s338 : Excludes 12 6 26 0x473a7aab571a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x473a7aab571a19184668785641132301 0 [(21,0x0,0x473a7aab15571a19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,4,false,[2]),(41,16,21,false,[]),(54,21,23,true,[6]),(55,16,4,false,[]),(57,16,4,true,[9]),(103,16,11,false,[]),(105,16,11,true,[9]),(121,16,18,false,[])]
    (by decide +kernel) ⟨s155,trivial⟩

theorem s339 : Excludes 12 6 26 0x3aab3714175719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3aab3714175719184668785641132301 0 [(52,0x0,0x343aab3714175719184668785641132301),(53,0x0,0x353aab3714175719184668785641132301),(171,0x0,0xab3b3a3714175719184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(36,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(70,16,9,false,[]),(74,16,4,false,[]),(75,4,9,false,[4]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s158,s159,s156,trivial⟩

theorem s340 : Excludes 12 6 26 0xab3b3a37175719184668785641132301 :=
  LayerReplay.replay validSix complete 0xab3b3a37175719184668785641132301 0 [(19,0x0,0xab133b3a37175719184668785641132301),(20,0x0,0xab3b3a3714175719184668785641132301),(52,0x0,0xab343b3a37175719184668785641132301),(53,0x693515,0xab133b3a37175719184668785641132301),(69,0x694515,0xab3b3a3714175719184668785641132301),(74,0x342402,0xaab343a37175719184668785641132301),(107,0x0,0x6bab3b3a37175719184668785641132301),(155,0x6915,0x6bab3b3a37175719184668785641132301)] [] [(2,0,1,false,[0,4]),(6,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(105,20,21,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s161,s156,s162,s161,s156,s237,s163,s163,trivial⟩

theorem s341 : Excludes 12 6 26 0x6bab3a37175719184668785641132301 :=
  ChargeStep.useChild 0x6bab3a37175719184668785641132301 0x6bab3a3714175719184668785641132301 0x14 4 (by decide +kernel) (s157)

theorem s342 : Excludes 12 6 26 0x3aab4537175719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3aab4537175719184668785641132301 0 [(19,0x0,0x133aab4537175719184668785641132301),(53,0x0,0x353aab4537175719184668785641132301),(171,0x694515,0xab3b3a3714175719184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,16,4,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(89,16,18,false,[]),(90,16,4,false,[]),(91,4,5,false,[5]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s164,s165,s156,trivial⟩

theorem s343 : Excludes 12 6 26 0x133aab37175719184668785641132301 :=
  LayerReplay.replay validSix complete 0x133aab37175719184668785641132301 0 [(52,0x0,0x343aab3714175719184668785641132301),(69,0x0,0x133aab4537175719184668785641132301),(171,0x0,0xab133b3a37175719184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(6,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(11,0,1,false,[0,4]),(35,16,9,false,[2]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(43,2,3,false,[2,4]),(54,5,7,false,[3,5]),(57,16,18,false,[]),(58,16,16,false,[]),(59,16,9,false,[]),(105,16,10,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,21,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s158,s164,s161,trivial⟩

theorem s344 : Excludes 12 6 26 0x343aab37175719184668785641132301 :=
  LayerReplay.replay validSix complete 0x343aab37175719184668785641132301 0 [(20,0x0,0x343aab3714175719184668785641132301),(69,0x0,0x353aab4537175719184668785641132301),(171,0x0,0xab343b3a37175719184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(36,16,4,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(70,16,10,false,[]),(73,16,18,false,[]),(74,0,1,false,[0]),(75,0,1,false,[0]),(105,16,10,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s158,s165,s162,trivial⟩

theorem s345 : Excludes 12 6 26 0x353aab37175719184668785641132301 :=
  LayerReplay.replay validSix complete 0x353aab37175719184668785641132301 0 [(20,0x0,0x353aab3714175719184668785641132301),(69,0x0,0x353aab4537175719184668785641132301),(171,0x693515,0xab133b3a37175719184668785641132301)] [] [(2,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(11,0,1,false,[0,4]),(37,16,16,false,[2]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(43,2,3,false,[2,4]),(86,16,10,false,[]),(89,16,18,false,[]),(90,16,16,false,[]),(91,16,5,false,[]),(105,16,10,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,21,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s159,s165,s161,trivial⟩

theorem s346 : Excludes 12 6 26 0x3a4aab37175719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a4aab37175719184668785641132301 0 [(19,0x0,0x133a4aab37175719184668785641132301),(53,0x0,0x353a4aab37175719184668785641132301),(171,0x34,0xab4b343a37175719184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(35,16,16,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(54,4,10,false,[3]),(57,16,18,false,[]),(59,0,1,false,[0]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s166,s167,s160,trivial⟩

theorem s347 : Excludes 12 6 26 0x15133a7a455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x15133a7a455719184668785641132301 0 [(91,0x0,0x5b15133a7a455719184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,16,26,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,16,26,true,[11]),(86,16,9,false,[]),(87,5,7,false,[5]),(89,16,18,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,5,7,false,[7]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s168,trivial⟩

theorem s348 : Excludes 12 6 26 0x9b3b3a7a455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b3b3a7a455719184668785641132301 0 [(19,0,0x139b3b3a7a455719184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(18,2,3,false,[1]),(21,16,4,false,[1]),(22,21,23,true,[6]),(23,5,7,false,[1]),(25,16,26,false,[]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(53,16,18,false,[3]),(54,21,23,true,[6]),(55,5,7,false,[3]),(57,20,21,false,[]),(87,16,18,false,[5]),(89,4,5,false,[5]),(103,5,7,false,[6]),(105,20,21,true,[9]),(121,16,18,false,[])]
    (by decide +kernel) ⟨charge validSix 0x139b3b3a7a455719184668785641132301 21 23 false 1 6 (by decide +kernel),trivial⟩

theorem s349 : Excludes 12 6 26 0x17011aab455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x17011aab455719184668785641132301 1 [(55,0x0,0x3717011aab455719184668785641132301)] [] [(18,0,1,false,[1]),(21,0,1,false,[1]),(22,0,1,false,[1]),(25,0,1,false,[]),(26,0,1,false,[]),(27,0,1,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(87,0,1,false,[]),(89,4,5,false,[5]),(90,4,5,false,[5]),(91,4,5,false,[5]),(103,16,17,true,[3,7]),(105,16,10,true,[3,9]),(106,21,23,true,[10]),(107,21,23,true,[11]),(121,16,17,true,[3,9]),(122,16,17,true,[3,10]),(123,16,17,true,[3,11]),(154,0,10,false,[1]),(155,16,18,true,[3,11]),(171,0,9,false,[1])]
    (by decide +kernel) ⟨s169,trivial⟩

theorem s350 : Excludes 12 6 26 0x7b011aab455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x7b011aab455719184668785641132301 1 [(59,0x0,0x3b7b011aab455719184668785641132301),(155,0x9a8a7b574a291308,0x76057554a3a55191816486876514313210)] [] [(18,0,1,false,[1]),(21,0,1,false,[1]),(22,21,23,true,[6]),(23,5,7,false,[1]),(25,0,1,false,[]),(26,0,1,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(87,4,5,false,[5]),(89,4,5,false,[5]),(90,4,5,false,[5]),(103,5,7,false,[6]),(105,16,10,true,[3,9]),(106,21,23,true,[10]),(121,5,7,false,[7]),(122,5,7,false,[7]),(154,4,10,false,[])]
    (by decide +kernel) ⟨s171,MirrorLayer.mirror 0x675057453a5a1519184668785641132301 0x76057554a3a55191816486876514313210 s236 (by decide +kernel),trivial⟩

theorem s351 : Excludes 12 6 26 0x7a151aab455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x7a151aab455719184668785641132301 0 [(58,0x0,0x3a7a151aab455719184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[]),(90,0,1,false,[0]),(91,4,5,false,[]),(103,5,7,false,[6]),(105,16,10,true,[3,9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(121,4,10,false,[]),(123,4,9,false,[]),(154,16,4,true,[3,10]),(155,16,18,true,[3,11]),(171,21,22,true,[11])]
    (by decide +kernel) ⟨s172,trivial⟩

theorem s352 : Excludes 12 6 26 0x7b151aab455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x7b151aab455719184668785641132301 0 [(59,0x0,0x3b7b151aab455719184668785641132301),(155,0x0,0x9b7b151aab455719184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[]),(90,4,5,false,[]),(103,5,7,false,[6]),(105,16,10,true,[3,9]),(106,21,23,true,[10]),(121,5,7,false,[7]),(122,5,7,false,[7]),(154,4,10,false,[])]
    (by decide +kernel) ⟨s173,s174,trivial⟩

theorem s353 : Excludes 12 6 26 0x3a7a1aab455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7a1aab455719184668785641132301 0 [(1,0x0,0x3a7a011aab455719184668785641132301),(18,0x1202,0x3a7a011aab455719184668785641132301),(21,0x0,0x3a7a151aab455719184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,16,9,false,[1,2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,26,27,true,[11]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,4,5,false,[5]),(103,5,7,false,[6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,16,9,false,[1]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s170,s170,s172,trivial⟩

theorem s354 : Excludes 12 6 26 0x3b7b1aab455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b7b1aab455719184668785641132301 0 [(1,0x0,0x3b7b011aab455719184668785641132301),(18,0x1202,0x3b7b011aab455719184668785641132301),(21,0x0,0x3b7b151aab455719184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,4,false,[]),(54,16,26,true,[6]),(55,16,16,false,[]),(57,16,16,true,[9]),(58,16,9,false,[1]),(87,16,18,false,[5]),(89,16,18,false,[]),(90,16,4,false,[5]),(103,5,7,false,[6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,5,7,false,[7]),(154,16,10,false,[1])]
    (by decide +kernel) ⟨s171,s171,s173,trivial⟩

theorem s355 : Excludes 12 6 26 0x133a7aab455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x133a7aab455719184668785641132301 0 [(21,0x0,0x15133a7aab455719184668785641132301),(23,0x0,0x17133a7aab455719184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,20,21,true,[6,9]),(57,16,4,true,[9]),(59,21,22,true,[11]),(89,16,18,false,[]),(91,4,5,false,[5]),(105,20,21,true,[9]),(107,21,23,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s175,s176,trivial⟩

theorem s356 : Excludes 12 6 26 0x4715133a7a5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x4715133a7a5719184668785641132301 0 [(123,0x9b7b6a564a35231801,0xb9a6a77570978652756486876542203210)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,9,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,16,false,[]),(54,16,26,true,[6]),(55,16,4,false,[]),(57,16,4,true,[9]),(59,16,26,true,[11]),(86,16,9,false,[]),(87,5,7,false,[5]),(89,16,18,false,[]),(91,5,9,false,[5]),(103,5,7,false,[]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x9b6a7a5707796825574668785624022301 0xb9a6a77570978652756486876542203210 s258 (by decide +kernel),trivial⟩

theorem s357 : Excludes 12 6 26 0x9b343b3a7a5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b343b3a7a5719184668785641132301 0 [(20,0x0,0x149b343b3a7a5719184668785641132301),(73,0x34,0x399b3b3a7a455719184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(18,2,3,false,[1]),(22,21,23,true,[6]),(23,5,7,false,[1,5]),(25,16,26,false,[]),(36,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(70,21,23,true,[6]),(71,5,7,false,[4,5]),(103,5,7,false,[5,6]),(105,20,21,true,[9]),(121,16,18,false,[])]
    (by decide +kernel) ⟨s178,s238,trivial⟩

theorem s358 : Excludes 12 6 26 0x1017473a7a5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x1017473a7a5719184668785641132301 0 [(3,0x9a8a7a6a584a291907,0x739196a670a79552756486876542203210),(11,0xab9b8b7a6a584a3729190b,0xb39196a670a79552756486876542203210),(55,0x794b342b1707,0x5618588a277a7906486889672445022301),(59,0xab796a4714,0x367079493b9b599a184668785641132301),(123,0x0,0x7b1017473a7a5719184668785641132301)] [] [(2,0,1,false,[0]),(6,21,23,true,[6]),(7,0,1,false,[]),(9,0,1,false,[]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(54,21,23,true,[6]),(57,16,4,true,[9]),(103,21,23,true,[7]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x3719696a077a5925574668785624022301 0x739196a670a79552756486876542203210 s254 (by decide +kernel),MirrorLayer.mirror 0x3b19696a077a5925574668785624022301 0xb39196a670a79552756486876542203210 s255 (by decide +kernel),s277,s242,s179,trivial⟩

theorem s359 : Excludes 12 6 26 0x3a1517477a5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a1517477a5719184668785641132301 0 [(55,0x9a897a69594a38231601,0x848098a8a56a5295a96486876542203210),(59,0xab897a6a584a3b231901,0xb7709896a6a79552756486876542203210),(123,0xab897b6a584a37231901,0x7098b696a6a79552756486876542203210)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,16,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,21,23,true,[6]),(57,16,4,true,[9]),(86,16,9,false,[]),(87,16,5,false,[]),(89,16,18,false,[]),(91,16,18,false,[5]),(103,21,23,true,[7]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x4808898a5aa625599a4668785624022301 0x848098a8a56a5295a96486876542203210 s274 (by decide +kernel),MirrorLayer.mirror 0x7b0789696a7a5925574668785624022301 0xb7709896a6a79552756486876542203210 s285 (by decide +kernel),MirrorLayer.mirror 0x7896b696a7a5925574668785624022301 0x7098b696a6a79552756486876542203210 s284 (by decide +kernel),trivial⟩

theorem s360 : Excludes 12 6 26 0x7b1517477a5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x7b1517477a5719184668785641132301 0 [(58,0xab897b6a584a37231901,0x7098b696a6a79552756486876542203210),(59,0xab897b6a584a36231901,0x9860b696a6a79552756486876542203210)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[]),(90,0,1,false,[0]),(91,4,5,false,[]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,22,true,[10]),(107,16,27,true,[3,11]),(121,4,10,false,[]),(122,4,9,false,[]),(154,16,4,true,[3,10]),(155,16,27,true,[3,11]),(171,16,27,true,[3,11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x7896b696a7a5925574668785624022301 0x7098b696a6a79552756486876542203210 s284 (by decide +kernel),MirrorLayer.mirror 0x89066b696a7a5925574668785624022301 0x9860b696a6a79552756486876542203210 s283 (by decide +kernel),trivial⟩

theorem s361 : Excludes 12 6 26 0x3a7b17477a5719184668785641132301 :=
  ChargeStep.useChild 0x3a7b17477a5719184668785641132301 0x7b1017473a7a5719184668785641132301 0x0 1 (by decide +kernel) (s179)

theorem s362 : Excludes 12 6 26 0x3b7b17477a5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b7b17477a5719184668785641132301 0 [(1,0xab897b6a584a362309,0x60b69196a6a79552756486876542203210),(18,0xab9a8a7b6a584a36291903,0x60b69196a6a79552756486876542203210),(21,0xab897b6a584a36231901,0x9860b696a6a79552756486876542203210)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,9,false,[1,2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,20,21,true,[9]),(58,21,22,true,[10]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,22,true,[10]),(121,16,18,false,[]),(122,4,9,false,[1]),(154,16,4,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x66b19696a7a5925574668785624022301 0x60b69196a6a79552756486876542203210 s282 (by decide +kernel),MirrorLayer.mirror 0x66b19696a7a5925574668785624022301 0x60b69196a6a79552756486876542203210 s282 (by decide +kernel),MirrorLayer.mirror 0x89066b696a7a5925574668785624022301 0x9860b696a6a79552756486876542203210 s283 (by decide +kernel),trivial⟩

theorem s363 : Excludes 12 6 26 0x1417011aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x1417011aab5719184668785641132301 2 [(55,0x0,0x371417011aab5719184668785641132301)] [] [(36,0,1,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(70,0,1,false,[4]),(71,0,1,false,[]),(73,0,1,false,[]),(74,0,1,false,[]),(75,0,1,false,[]),(103,16,17,true,[3,7]),(105,0,10,true,[9]),(106,21,23,true,[10]),(107,0,9,true,[11]),(121,16,17,true,[3,9]),(122,16,17,true,[3,10]),(123,16,17,true,[3,11]),(154,0,10,false,[]),(155,16,18,true,[3,11]),(171,0,9,false,[])]
    (by decide +kernel) ⟨s180,trivial⟩

theorem s364 : Excludes 12 6 26 0x3717011aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3717011aab5719184668785641132301 1 [(20,0x0,0x371417011aab5719184668785641132301),(69,0x0,0x3717011aab455719184668785641132301)] [] [(18,0,1,false,[1,4]),(19,16,16,false,[]),(22,0,1,false,[1,4]),(25,0,1,false,[4]),(26,0,1,false,[4]),(27,0,1,false,[4]),(35,2,3,false,[2,4]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(43,2,3,false,[2,4]),(54,16,17,true,[6]),(57,16,17,true,[9]),(58,16,17,true,[10]),(59,16,17,true,[11]),(105,16,10,true,[9]),(106,21,23,true,[10]),(107,21,23,true,[11]),(154,0,10,false,[1]),(155,16,18,true,[11]),(171,0,9,false,[1])]
    (by decide +kernel) ⟨s180,s169,trivial⟩

theorem s365 : Excludes 12 6 26 0x3a7a011aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7a011aab5719184668785641132301 1 [(59,0,0x3b3a7a011aab5719184668785641132301),(19,0xab9b8b7958463723170b,0x717097b1b9ba9552756486876542203210),(69,0x0,0x3a7a011aab455719184668785641132301),(71,0x0,0x473a7a011aab5719184668785641132301)] [] [(18,0,1,false,[1,4]),(22,21,23,true,[6]),(23,18,9,false,[1]),(25,0,1,false,[4]),(27,0,1,false,[4]),(35,2,3,false,[2,4]),(38,2,3,false,[2,4]),(39,16,9,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2,4]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,16,21,true,[9]),(103,5,7,false,[5,6]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,16,9,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨charge validSix 0x3b3a7a011aab5719184668785641132301 26 27 false 4 11 (by decide +kernel),MirrorLayer.mirror 0x1707791b9bab5925574668785624022301 0x717097b1b9ba9552756486876542203210 s286 (by decide +kernel),s170,s181,trivial⟩

theorem s366 : Excludes 12 6 26 0x3b7b011aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b7b011aab5719184668785641132301 1 [(69,0x0,0x3b7b011aab455719184668785641132301),(71,0x0,0x473b7b011aab5719184668785641132301)] [] [(18,0,1,false,[1,4]),(19,4,26,false,[4]),(22,21,23,true,[6]),(23,5,7,false,[1,5]),(25,0,1,false,[4]),(26,0,1,false,[4]),(35,2,3,false,[2,4]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(54,16,9,true,[6]),(55,16,16,false,[]),(57,16,16,true,[9]),(58,16,9,false,[]),(103,5,7,false,[5,6]),(105,16,10,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,5,7,false,[5,7]),(154,16,10,false,[])]
    (by decide +kernel) ⟨s171,s182,trivial⟩

theorem s367 : Excludes 12 6 26 0x477b011aab5719184668785641132301 :=
  ChargeStep.useChild 0x477b011aab5719184668785641132301 0x57a79196b6ba9552756486876542203210 0xab897a6b584b392309 27 (by decide +kernel) (MirrorLayer.mirror 0x757a19696bab5925574668785624022301 0x57a79196b6ba9552756486876542203210 s225 (by decide +kernel))

theorem s368 : Excludes 12 6 26 0x9b7b011aab5719184668785641132301 :=
  ChargeStep.useChild 0x9b7b011aab5719184668785641132301 0x57a79196b6ba9552756486876542203210 0xab897a6b584b392309 4 (by decide +kernel) (MirrorLayer.mirror 0x757a19696bab5925574668785624022301 0x57a79196b6ba9552756486876542203210 s225 (by decide +kernel))

theorem s369 : Excludes 12 6 26 0x3a7a141aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7a141aab5719184668785641132301 0 [(69,0x0,0x3a7a151aab455719184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(36,0,1,false,[0,2]),(38,2,3,false,[2]),(39,16,9,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(52,16,4,false,[]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,26,27,true,[11]),(70,16,4,false,[4]),(71,16,16,false,[4]),(75,0,1,false,[0]),(103,5,7,false,[5,6]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,16,9,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s172,trivial⟩

theorem s370 : Excludes 12 6 26 0x3b7b141aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b7b141aab5719184668785641132301 0 [(69,0x0,0x3b7b151aab455719184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(36,0,1,false,[0,2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(52,16,4,false,[]),(54,16,9,true,[6]),(55,16,16,false,[]),(57,16,16,true,[9]),(58,16,9,false,[]),(70,16,4,false,[4]),(71,16,16,false,[4]),(74,0,1,false,[0]),(103,5,7,false,[5,6]),(105,16,10,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,5,7,false,[5,7]),(154,16,10,false,[])]
    (by decide +kernel) ⟨s173,trivial⟩

theorem s371 : Excludes 12 6 26 0x9b7b141aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b7b141aab5719184668785641132301 0 [(69,0x0,0x9b7b151aab455719184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(36,0,1,false,[0,2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(70,4,4,false,[4]),(71,4,4,false,[4]),(73,0,1,false,[0]),(74,0,1,false,[0]),(103,5,7,false,[5,6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,20,21,false,[]),(122,5,7,false,[5,7]),(154,25,26,true,[10])]
    (by decide +kernel) ⟨s174,trivial⟩

theorem s372 : Excludes 12 6 26 0x3a7a151aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7a151aab5719184668785641132301 0 [(59,0,0x3b3a7a151aab5719184668785641132301),(69,0x0,0x3a7a151aab455719184668785641132301),(71,0x0,0x473a7a151aab5719184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(7,0,1,false,[0,4]),(9,0,1,false,[0,4]),(11,0,1,false,[0,4]),(35,2,3,false,[2,4]),(37,16,16,false,[2]),(38,2,3,false,[2,4]),(39,16,9,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2,4]),(53,16,16,false,[]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,16,21,true,[9]),(86,16,5,false,[5]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,16,5,false,[]),(103,5,7,false,[6]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,16,9,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨charge validSix 0x3b3a7a151aab5719184668785641132301 26 27 false 4 11 (by decide +kernel),s172,s183,trivial⟩

theorem s373 : Excludes 12 6 26 0x477a151aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x477a151aab5719184668785641132301 0 [(58,0x0,0x473a7a151aab5719184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[]),(91,4,5,false,[]),(103,5,7,false,[]),(105,16,10,true,[3,9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(121,4,10,false,[]),(122,0,1,false,[0]),(123,4,9,false,[]),(154,16,4,true,[3,10]),(155,16,18,true,[3,11]),(171,21,22,true,[11])]
    (by decide +kernel) ⟨s183,trivial⟩

theorem s374 : Excludes 12 6 26 0x3b7b151aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b7b151aab5719184668785641132301 0 [(69,0x0,0x3b7b151aab455719184668785641132301),(71,0x0,0x473b7b151aab5719184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(7,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(35,2,3,false,[2,4]),(37,16,16,false,[2]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(53,16,16,false,[]),(54,16,9,true,[6]),(55,16,16,false,[]),(57,16,16,true,[9]),(58,16,9,false,[]),(86,16,5,false,[5]),(87,16,18,false,[5]),(89,16,18,false,[]),(90,16,5,false,[]),(103,5,7,false,[6]),(105,16,10,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,5,7,false,[7]),(154,16,10,false,[])]
    (by decide +kernel) ⟨s173,s184,trivial⟩

theorem s375 : Excludes 12 6 26 0x477b151aab5719184668785641132301 :=
  ChargeStep.useChild 0x477b151aab5719184668785641132301 0x9b477b151aab5719184668785641132301 0x0 27 (by decide +kernel) (s185)

theorem s376 : Excludes 12 6 26 0x9b7b151aab5719184668785641132301 :=
  ChargeStep.useChild 0x9b7b151aab5719184668785641132301 0x9b477b151aab5719184668785641132301 0x0 4 (by decide +kernel) (s185)

theorem s377 : Excludes 12 6 26 0x473a7a1aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x473a7a1aab5719184668785641132301 0 [(1,0x0,0x473a7a011aab5719184668785641132301),(18,0x1202,0x473a7a011aab5719184668785641132301),(21,0x0,0x473a7a151aab5719184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(54,21,23,true,[6]),(55,16,4,false,[]),(57,16,4,true,[9]),(59,26,27,true,[11]),(103,5,7,false,[5]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,4,9,false,[1]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s181,s181,s183,trivial⟩

theorem s378 : Excludes 12 6 26 0x473b7b1aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x473b7b1aab5719184668785641132301 0 [(1,0x0,0x473b7b011aab5719184668785641132301),(18,0x1202,0x473b7b011aab5719184668785641132301),(21,0x0,0x473b7b151aab5719184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,26,true,[6]),(55,16,4,false,[]),(57,16,16,true,[9]),(58,16,9,false,[1]),(103,5,7,false,[5]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,26,27,true,[10]),(154,16,10,false,[1])]
    (by decide +kernel) ⟨s182,s182,s184,trivial⟩

theorem s379 : Excludes 12 6 26 0x9b477b1aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b477b1aab5719184668785641132301 0 [(1,0xab897a6b584b392309,0x57a79196b6ba9552756486876542203210),(18,0xab897a6b584b291903,0x57a79196b6ba9552756486876542203210),(21,0x0,0x9b477b151aab5719184668785641132301)] [] [(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(103,5,7,false,[5]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,25,26,true,[9]),(122,26,27,true,[10]),(154,25,26,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x757a19696bab5925574668785624022301 0x57a79196b6ba9552756486876542203210 s225 (by decide +kernel),MirrorLayer.mirror 0x757a19696bab5925574668785624022301 0x57a79196b6ba9552756486876542203210 s225 (by decide +kernel),s185,trivial⟩

theorem s380 : Excludes 12 6 26 0x17011a4aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x17011a4aab5719184668785641132301 1 [(55,0x0,0x3717011a4aab5719184668785641132301)] [] [(18,0,1,false,[1]),(22,0,1,false,[1]),(25,0,1,false,[]),(26,0,1,false,[]),(27,0,1,false,[]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(103,16,17,true,[3,7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(107,21,23,true,[11]),(121,16,17,true,[3,9]),(122,16,17,true,[3,10]),(123,16,17,true,[3,11]),(154,4,10,false,[]),(155,16,18,true,[3,11]),(171,4,9,false,[])]
    (by decide +kernel) ⟨s186,trivial⟩

theorem s381 : Excludes 12 6 26 0x7b011a4aab5719184668785641132301 :=
  ChargeStep.useChild 0x7b011a4aab5719184668785641132301 0x57a79196b6ba9552756486876542203210 0xab897a6b584b392309 27 (by decide +kernel) (MirrorLayer.mirror 0x757a19696bab5925574668785624022301 0x57a79196b6ba9552756486876542203210 s225 (by decide +kernel))

theorem s382 : Excludes 12 6 26 0x7a151a4aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x7a151a4aab5719184668785641132301 0 [(58,0x0,0x3a7a151a4aab5719184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[]),(91,4,5,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(121,4,10,false,[]),(123,4,9,false,[]),(154,16,4,true,[3,10]),(155,16,18,true,[3,11]),(171,21,22,true,[11])]
    (by decide +kernel) ⟨s188,trivial⟩

theorem s383 : Excludes 12 6 26 0x7b151a4aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x7b151a4aab5719184668785641132301 0 [(59,0x0,0x3b7b151a4aab5719184668785641132301),(155,0x0,0x9b7b151aab455719184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[]),(90,4,5,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,5,7,false,[7]),(122,5,7,false,[7]),(154,4,10,false,[])]
    (by decide +kernel) ⟨s189,s174,trivial⟩

theorem s384 : Excludes 12 6 26 0x3a7a1a4aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7a1a4aab5719184668785641132301 0 [(1,0x0,0x3a7a011a4aab5719184668785641132301),(18,0x1202,0x3a7a011a4aab5719184668785641132301),(21,0x0,0x3a7a151a4aab5719184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,9,false,[1,2]),(41,16,21,false,[]),(43,2,3,false,[2]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,26,27,true,[11]),(103,5,7,false,[5,6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,4,9,false,[1]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s187,s187,s188,trivial⟩

theorem s385 : Excludes 12 6 26 0x3b7b1a4aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b7b1a4aab5719184668785641132301 0 [(1,0x0,0x13b7b1a4aab5719184668785641132301),(18,0x1202,0x13b7b1a4aab5719184668785641132301),(21,0x0,0x3b7b151a4aab5719184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,26,true,[6]),(55,16,16,false,[]),(57,16,16,true,[9]),(58,16,26,true,[10]),(103,5,7,false,[5,6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,5,7,false,[5,7]),(154,4,10,false,[1])]
    (by decide +kernel) ⟨s190,s190,s189,trivial⟩

theorem s386 : Excludes 12 6 26 0x9b7b1a4aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b7b1a4aab5719184668785641132301 0 [(1,0xab897a6b584b392309,0x57a79196b6ba9552756486876542203210),(18,0xab897a6b584b291903,0x57a79196b6ba9552756486876542203210),(21,0x0,0x9b7b151aab455719184668785641132301)] [] [(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(103,5,7,false,[5,6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,20,21,false,[]),(122,5,7,false,[5,7]),(154,25,26,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x757a19696bab5925574668785624022301 0x57a79196b6ba9552756486876542203210 s225 (by decide +kernel),MirrorLayer.mirror 0x757a19696bab5925574668785624022301 0x57a79196b6ba9552756486876542203210 s225 (by decide +kernel),s174,trivial⟩

theorem s387 : Excludes 12 6 26 0x133a7a4aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x133a7a4aab5719184668785641132301 0 [(21,0x0,0x15133a7a4aab5719184668785641132301),(23,0x9b8a7a3a,0x133a4aab37175719184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(54,20,21,true,[6,9]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,21,22,true,[11]),(103,4,10,false,[6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,0,1,false,[0]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s191,s166,trivial⟩

theorem s388 : Excludes 12 6 26 0x14133a7aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x14133a7aab5719184668785641132301 0 [(69,0x0,0x15133a7aab455719184668785641132301),(71,0x0,0x4714133a7aab5719184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(52,0,1,false,[0]),(54,20,21,true,[6,9]),(57,16,4,true,[9]),(59,21,22,true,[11]),(70,16,9,false,[]),(75,4,9,false,[4]),(105,20,21,true,[9]),(107,21,23,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s175,s192,trivial⟩

theorem s389 : Excludes 12 6 26 0x15133a7aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x15133a7aab5719184668785641132301 0 [(69,0x0,0x15133a7aab455719184668785641132301),(71,0x0,0x4715133a7aab5719184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(9,0,1,false,[0,4]),(11,0,1,false,[0,4]),(35,2,3,false,[2,4]),(37,16,9,false,[2]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(43,2,3,false,[2,4]),(53,16,16,false,[]),(54,20,21,true,[6,9]),(57,16,21,true,[9]),(59,21,22,true,[11]),(86,16,9,false,[]),(89,16,18,false,[]),(91,5,7,false,[7]),(105,20,21,true,[9]),(107,21,23,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s175,s193,trivial⟩

theorem s390 : Excludes 12 6 26 0x17133a7aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x17133a7aab5719184668785641132301 0 [(69,0x0,0x17133a7aab455719184668785641132301),(71,0x0,0x4714133a7aab5719184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(6,0,1,false,[0,4]),(7,0,1,false,[0,4]),(9,0,1,false,[0,4]),(11,0,1,false,[0,4]),(35,2,3,false,[2,4]),(38,2,3,false,[2,4]),(39,16,9,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2,4]),(54,20,21,true,[6,9]),(55,16,16,false,[]),(57,16,21,true,[9]),(59,21,22,true,[11]),(103,5,7,false,[5,6]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,16,9,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s176,s192,trivial⟩

theorem s391 : Excludes 12 6 26 0x47133a7aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x47133a7aab5719184668785641132301 0 [(21,0x0,0x4715133a7aab5719184668785641132301),(23,0x0,0x4714133a7aab5719184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,4,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(54,20,21,true,[6,9]),(55,16,4,false,[]),(57,16,4,true,[9]),(59,21,22,true,[11]),(103,16,10,false,[]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,0,1,false,[0]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s193,s192,trivial⟩

theorem s392 : Excludes 12 6 26 0x17473b7bab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x17473b7bab5719184668785641132301 0 [(1,0x0,0x117473b7bab5719184668785641132301),(18,0x1202,0x117473b7bab5719184668785641132301),(21,0x0,0x1517473b7bab5719184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,26,true,[6]),(55,16,26,true,[7]),(57,16,16,true,[9]),(58,16,16,false,[]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,21,22,false,[]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s194,s194,s195,trivial⟩

theorem s393 : Excludes 12 6 26 0x117477bab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x117477bab5719184668785641132301 1 [(26,0x0,0x1a0117477bab5719184668785641132301),(55,0x9b897967584b362309,0xa542649196b6ba40946486876542203210),(59,0x0,0x117473b7bab5719184668785641132301),(155,0xab7b69,0x5901166b6a491a9a184668785641132301)] [] [(18,0,1,false,[1]),(22,21,23,true,[6]),(23,0,1,false,[]),(25,0,1,false,[]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,5,7,false,[5]),(122,21,22,true,[11]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s196,MirrorLayer.mirror 0x5a244619696bab04494668785624022301 0xa542649196b6ba40946486876542203210 s248 (by decide +kernel),s194,s239,trivial⟩

theorem s394 : Excludes 12 6 26 0x3717477bab5719184668785641132301 :=
  ChargeStep.useChild 0x3717477bab5719184668785641132301 0xa542649196b6ba40946486876542203210 0x9b897967584b36231901 1 (by decide +kernel) (MirrorLayer.mirror 0x5a244619696bab04494668785624022301 0xa542649196b6ba40946486876542203210 s248 (by decide +kernel))

theorem s395 : Excludes 12 6 26 0x151a1339794557184668785641132301 :=
  LayerReplay.replay validSix complete 0x151a1339794557184668785641132301 0 [(91,0x9a,0x5b15133a7a455719184668785641132301),(171,0xab9b796a3713,0x1635373b9b59499a184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(35,16,21,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(53,16,16,false,[]),(54,16,21,true,[6]),(55,16,16,false,[]),(58,16,4,true,[10]),(59,16,4,true,[11]),(86,21,23,true,[6]),(87,5,7,false,[5]),(90,4,5,false,[]),(103,5,7,false,[6]),(106,20,21,true,[3,10]),(107,21,23,true,[11]),(122,16,18,false,[]),(123,5,7,false,[7])]
    (by decide +kernel) ⟨s168,s240,trivial⟩

theorem s396 : Excludes 12 6 26 0xab1a1339794557184668785641132301 :=
  LayerReplay.replay validSix complete 0xab1a1339794557184668785641132301 0 [(26,0,0x1aab1a1339794557184668785641132301),(21,0xab9b796a3713,0x1635373b9b59499a184668785641132301),(59,0x9a8a7a675b4834231601,0xb775b770a7869552756486876542203210),(107,0xab8a7a67594835231601,0x658a74b772a79760848698764254203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(22,21,23,true,[6]),(23,5,7,false,[1]),(35,16,21,false,[]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(42,2,3,false,[2]),(53,16,16,false,[]),(54,16,21,true,[6]),(55,16,16,false,[]),(58,16,4,true,[10]),(87,16,18,false,[5]),(90,16,16,false,[5]),(103,5,7,false,[6]),(106,21,23,true,[10]),(122,5,7,false,[7])]
    (by decide +kernel) ⟨charge validSix 0x1aab1a1339794557184668785641132301 21 23 false 1 6 (by decide +kernel),s240,MirrorLayer.mirror 0x7b577b077a685925574668785624022301 0xb775b770a7869552756486876542203210 s253 (by decide +kernel),MirrorLayer.mirror 0x56a8477b277a7906486889672445022301 0x658a74b772a79760848698764254203210 s276 (by decide +kernel),trivial⟩

theorem s397 : Excludes 12 6 26 0x353b3a39794557184668785641132301 :=
  LayerReplay.replay validSix complete 0x353b3a39794557184668785641132301 0 [(27,0x9b8b7a69564938231b01,0xb5969770a7869552756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(18,16,21,false,[]),(21,5,10,false,[]),(22,21,23,true,[6]),(23,16,18,false,[]),(26,16,4,true,[10]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,16,10,false,[]),(87,16,18,false,[5]),(90,16,4,false,[]),(91,4,5,false,[]),(103,5,7,false,[6]),(106,16,25,true,[10]),(107,21,23,true,[11]),(122,16,16,false,[]),(123,5,7,false,[7]),(171,16,25,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x5b6979077a685925574668785624022301 0xb5969770a7869552756486876542203210 s250 (by decide +kernel),trivial⟩

theorem s398 : Excludes 12 6 26 0x1b3bab39794557184668785641132301 :=
  LayerReplay.replay validSix complete 0x1b3bab39794557184668785641132301 0 [(19,0x9a8a7a675b4834231601,0xb775b770a7869552756486876542203210),(26,0x8a7b5a4835291603,0xa157a7ba70978652756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(21,4,5,false,[1]),(22,21,23,true,[6]),(23,16,18,false,[]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,16,26,false,[2]),(42,2,3,false,[2]),(53,16,18,false,[3]),(54,21,23,true,[6]),(55,16,26,false,[]),(58,16,25,false,[]),(87,16,18,false,[5]),(90,16,16,false,[5]),(103,5,7,false,[6]),(106,21,23,true,[10]),(122,16,18,false,[7])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x7b577b077a685925574668785624022301 0xb775b770a7869552756486876542203210 s253 (by decide +kernel),MirrorLayer.mirror 0x1a757aab07796825574668785624022301 0xa157a7ba70978652756486876542203210 s262 (by decide +kernel),trivial⟩

theorem s399 : Excludes 12 6 26 0x599b171a9a4557184668785641132301 :=
  LayerReplay.replay validSix complete 0x599b171a9a4557184668785641132301 0 [(55,0x0,0x599b37171a9a4557184668785641132301),(58,0xab89685b4835231901,0xb6ba975095a98652756486876542203210),(106,0x9b8a7b675b483a231a01,0xa5b6b95495a98652756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(22,5,7,false,[1]),(25,4,4,false,[1]),(27,5,7,false,[1]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(103,20,21,true,[7,10]),(105,4,9,false,[]),(107,21,23,true,[11]),(121,4,9,false,[]),(123,4,25,true,[10,11]),(155,4,5,false,[])]
    (by decide +kernel) ⟨s197,MirrorLayer.mirror 0x6bab7905599a6825574668785624022301 0xb6ba975095a98652756486876542203210 s287 (by decide +kernel),MirrorLayer.mirror 0x5a6b9b45599a6825574668785624022301 0xa5b6b95495a98652756486876542203210 s264 (by decide +kernel),trivial⟩

theorem s400 : Excludes 12 6 26 0x3a151b1a9a4557184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a151b1a9a4557184668785641132301 0 [(87,0xab7b6b574b35231801,0x76b6ba5095a98652756486876542203210),(121,0xab796b564b35231801,0xb6ba975095a98652756486876542203210)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,16,4,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(53,16,18,false,[]),(54,16,16,true,[6]),(55,16,18,false,[]),(57,16,16,false,[]),(59,16,18,true,[11]),(86,5,11,false,[]),(89,5,11,false,[5]),(91,4,5,false,[]),(103,21,23,true,[7]),(105,21,23,true,[9]),(107,20,21,true,[11]),(123,25,27,true,[11]),(155,20,21,false,[])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x676bab05599a6825574668785624022301 0x76b6ba5095a98652756486876542203210 s263 (by decide +kernel),MirrorLayer.mirror 0x6bab7905599a6825574668785624022301 0xb6ba975095a98652756486876542203210 s287 (by decide +kernel),trivial⟩

theorem s401 : Excludes 12 6 26 0x6a151b1a9a4557184668785641132301 :=
  LayerReplay.replay validSix complete 0x6a151b1a9a4557184668785641132301 0 [(87,0xab9a67564b38231801,0x65b6b95495a98652756486876542203210),(121,0xab9a7a67564b38231801,0xa5b6b95495a98652756486876542203210)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(86,5,11,false,[]),(89,5,11,false,[5]),(91,4,5,false,[]),(103,21,23,true,[7]),(105,21,23,false,[]),(107,20,21,true,[11]),(123,25,27,true,[11]),(155,20,21,false,[])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x566b9b45599a6825574668785624022301 0x65b6b95495a98652756486876542203210 s265 (by decide +kernel),MirrorLayer.mirror 0x5a6b9b45599a6825574668785624022301 0xa5b6b95495a98652756486876542203210 s264 (by decide +kernel),trivial⟩

theorem s402 : Excludes 12 6 26 0x599b3a1a9a4557184668785641132301 :=
  LayerReplay.replay validSix complete 0x599b3a1a9a4557184668785641132301 0 [(23,0xab89685b4835231901,0xb6ba975095a98652756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(19,16,16,false,[]),(22,21,23,true,[6]),(25,4,9,false,[1]),(27,25,26,true,[11]),(35,16,4,false,[]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(54,16,16,true,[6]),(55,16,18,false,[]),(57,16,18,false,[]),(59,16,18,true,[11]),(103,21,23,true,[7]),(105,16,9,false,[]),(107,21,23,true,[11]),(121,4,9,false,[]),(123,25,26,true,[11]),(155,4,5,false,[])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x6bab7905599a6825574668785624022301 0xb6ba975095a98652756486876542203210 s287 (by decide +kernel),trivial⟩

theorem s403 : Excludes 12 6 26 0x3b6b6a1a9a4557184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b6b6a1a9a4557184668785641132301 0 [(19,0xab9a896b564835231901,0x9550b55495a98652756486876542203210),(23,0xab9b8a7969564837231a01,0xa554a5ba70978652756486876542203210),(55,0xab9b8a69574836231a01,0x7554a5ba70978652756486876542203210),(57,0x9b896b56483a231901,0xa550b55495a98652756486876542203210),(121,0x17,0x193b6b456a1a599a184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(18,2,3,false,[1]),(21,16,4,false,[1]),(22,5,11,false,[1]),(25,20,21,false,[]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(53,16,18,false,[]),(54,16,16,false,[]),(86,16,4,false,[5]),(87,0,1,false,[0]),(89,16,16,false,[5]),(103,5,11,false,[6]),(105,5,11,false,[6])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x59055b45599a6825574668785624022301 0x9550b55495a98652756486876542203210 s288 (by decide +kernel),MirrorLayer.mirror 0x5a455aab07796825574668785624022301 0xa554a5ba70978652756486876542203210 s259 (by decide +kernel),MirrorLayer.mirror 0x57455aab07796825574668785624022301 0x7554a5ba70978652756486876542203210 s260 (by decide +kernel),MirrorLayer.mirror 0x5a055b45599a6825574668785624022301 0xa550b55495a98652756486876542203210 s289 (by decide +kernel),s241,trivial⟩

theorem s404 : Excludes 12 6 26 0x599b6a1a9a4557184668785641132301 :=
  LayerReplay.replay validSix complete 0x599b6a1a9a4557184668785641132301 0 [(23,0x9b8a7b675b483a231a01,0xa5b6b95495a98652756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(22,21,23,false,[]),(25,4,9,false,[1]),(27,25,26,true,[11]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(103,21,23,true,[7]),(105,5,9,false,[]),(107,25,26,true,[11]),(121,4,9,false,[]),(123,25,26,true,[11]),(155,4,5,false,[])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x5a6b9b45599a6825574668785624022301 0xa5b6b95495a98652756486876542203210 s264 (by decide +kernel),trivial⟩

theorem s405 : Excludes 12 6 26 0x3aab39799a4557184668785641132301 :=
  LayerReplay.replay validSix complete 0x3aab39799a4557184668785641132301 0 [(53,0x0,0x353aab39799a4557184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(10,0,1,false,[0]),(18,16,21,false,[]),(21,16,18,false,[]),(22,21,23,true,[6]),(26,16,4,true,[10]),(37,16,4,false,[2]),(38,2,3,false,[2]),(42,2,3,false,[2]),(90,16,4,false,[]),(106,21,22,true,[10])]
    (by decide +kernel) ⟨s198,trivial⟩

theorem s406 : Excludes 12 6 26 0x599b3a7a9a4557184668785641132301 :=
  LayerReplay.replay validSix complete 0x599b3a7a9a4557184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,16,21,false,[]),(19,4,25,false,[]),(22,21,23,true,[6]),(23,16,18,false,[]),(25,5,9,false,[]),(27,25,26,true,[11]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(54,16,25,true,[6]),(55,16,16,false,[]),(57,16,4,false,[]),(59,16,25,true,[11]),(103,5,7,false,[6]),(105,16,9,false,[]),(107,21,23,true,[11]),(121,16,18,false,[7]),(123,5,7,false,[7]),(155,4,5,false,[])]
    (by decide +kernel) trivial

theorem s407 : Excludes 12 6 26 0x3bab599b9a4557184668785641132301 :=
  LayerReplay.replay validSix complete 0x3bab599b9a4557184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,16,21,false,[]),(19,4,25,false,[]),(22,21,23,true,[6]),(23,16,18,false,[]),(25,5,9,false,[]),(26,25,26,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(54,16,25,true,[6]),(55,16,25,true,[7]),(57,16,25,true,[9]),(58,16,16,false,[]),(103,21,23,true,[7]),(105,16,9,false,[]),(106,21,23,true,[10]),(121,4,9,false,[]),(122,25,26,true,[10]),(154,16,9,false,[9])]
    (by decide +kernel) trivial

theorem s408 : Excludes 12 6 26 0x1b4b343a397957184668785641132301 :=
  LayerReplay.replay validSix complete 0x1b4b343a397957184668785641132301 0 [(69,0xab9b796a,0x1635373b9b59499a184668785641132301),(107,0x9a7968584b3a231601,0x5465b6a6a7709752756486876542203210),(171,0x9a8b796b584b3a231601,0x7565b6a6a7709752756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(20,4,10,false,[1]),(22,21,23,true,[6]),(23,5,7,false,[1,5]),(26,16,25,true,[10]),(36,16,21,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(42,2,3,false,[2]),(70,4,10,false,[4]),(71,16,18,false,[4]),(74,0,1,false,[0]),(103,5,7,false,[5,6]),(106,16,25,true,[10]),(122,16,16,false,[])]
    (by decide +kernel) ⟨s240,MirrorLayer.mirror 0x45566b6a7a077925574668785624022301 0x5465b6a6a7709752756486876542203210 s292 (by decide +kernel),MirrorLayer.mirror 0x57566b6a7a077925574668785624022301 0x7565b6a6a7709752756486876542203210 s293 (by decide +kernel),trivial⟩

theorem s409 : Excludes 12 6 26 0x47353b3a397957184668785641132301 :=
  LayerReplay.replay validSix complete 0x47353b3a397957184668785641132301 0 [(27,0xab9b8b79695a4938231b01,0xb5969770a7869552756486876542203210),(123,0x9b8b796a564a38231b01,0x97a6a77570978652756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(18,16,21,false,[]),(21,5,10,false,[1]),(22,21,23,true,[6]),(23,16,18,false,[]),(26,16,4,true,[10]),(37,16,21,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,16,10,false,[]),(87,16,18,false,[5]),(90,16,16,false,[]),(91,16,5,false,[]),(103,5,7,false,[]),(106,16,25,true,[10]),(107,21,23,true,[11]),(122,16,4,false,[]),(171,16,25,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x5b6979077a685925574668785624022301 0xb5969770a7869552756486876542203210 s250 (by decide +kernel),MirrorLayer.mirror 0x796a7a5707796825574668785624022301 0x97a6a77570978652756486876542203210 s257 (by decide +kernel),trivial⟩

theorem s410 : Excludes 12 6 26 0x6b1bab47397957184668785641132301 :=
  LayerReplay.replay validSix complete 0x6b1bab47397957184668785641132301 0 [(19,0x9b8b7868584937231b01,0x54a5baa796709752756486876542203210),(23,0x9b8b7868584937231b01,0xb654a5ba96709752756486876542203210),(58,0x9b8a786858493b231a01,0x54a5baa796709752756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(22,21,23,false,[]),(26,20,21,false,[]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,26,false,[2]),(42,2,3,false,[2]),(54,21,23,true,[6]),(55,16,4,false,[]),(103,5,7,false,[5]),(106,21,23,false,[]),(122,16,18,false,[7])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x455aab7a69077925574668785624022301 0x54a5baa796709752756486876542203210 s291 (by decide +kernel),MirrorLayer.mirror 0x6b455aab69077925574668785624022301 0xb654a5ba96709752756486876542203210 s267 (by decide +kernel),MirrorLayer.mirror 0x455aab7a69077925574668785624022301 0x54a5baa796709752756486876542203210 s291 (by decide +kernel),trivial⟩

theorem s411 : Excludes 12 6 26 0x1a4a1bab397957184668785641132301 :=
  LayerReplay.replay validSix complete 0x1a4a1bab397957184668785641132301 0 [(21,0x0,0x151a4a1bab397957184668785641132301),(59,0x8b7968564837231b01,0xba75a5ba70978652756486876542203210),(107,0x0,0x6b1a4a1bab397957184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(19,4,10,false,[1]),(22,4,10,false,[1]),(23,16,16,false,[1]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(42,2,3,false,[2]),(54,21,23,true,[6]),(55,16,16,false,[]),(58,26,27,true,[10,11]),(103,5,7,false,[5,6]),(106,21,23,true,[10]),(122,5,7,false,[5,7])]
    (by decide +kernel) ⟨s199,MirrorLayer.mirror 0xab575aab07796825574668785624022301 0xba75a5ba70978652756486876542203210 s261 (by decide +kernel),s200,trivial⟩

theorem s412 : Excludes 12 6 26 0x6b4a1bab397957184668785641132301 :=
  LayerReplay.replay validSix complete 0x6b4a1bab397957184668785641132301 0 [(19,0xab8a7a67594835231601,0x658a74b772a79760848698764254203210),(26,0x0,0x6b1a4a1bab397957184668785641132301),(58,0x9a8b7a67594836231b01,0x658a74b772a79760848698764254203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(22,21,23,false,[]),(23,5,7,false,[1,5]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,26,false,[2]),(42,2,3,false,[2]),(54,21,23,true,[6]),(55,16,16,false,[]),(103,5,7,false,[5,6]),(106,21,23,false,[]),(122,16,18,false,[7])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x56a8477b277a7906486889672445022301 0x658a74b772a79760848698764254203210 s276 (by decide +kernel),s200,MirrorLayer.mirror 0x56a8477b277a7906486889672445022301 0x658a74b772a79760848698764254203210 s276 (by decide +kernel),trivial⟩

theorem s413 : Excludes 12 6 26 0x1b134aab397957184668785641132301 :=
  LayerReplay.replay validSix complete 0x1b134aab397957184668785641132301 0 [(26,0,0x1a1b134aab397957184668785641132301),(21,0xab9a8a796b584b35231a01,0xa8a775b6ba709752756486876542203210),(59,0x9a8a7a675b4834231601,0xb775b770a7869552756486876542203210),(107,0xab8a7a67594835231601,0x658a74b772a79760848698764254203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(22,21,23,true,[6]),(23,5,7,false,[1,5]),(35,16,21,false,[]),(38,2,3,false,[2]),(39,2,3,false,[2]),(42,2,3,false,[2]),(54,16,21,true,[6]),(55,16,16,false,[]),(58,16,4,true,[10]),(103,5,7,false,[5,6]),(106,21,23,true,[10]),(122,16,18,false,[7])]
    (by decide +kernel) ⟨charge validSix 0x1a1b134aab397957184668785641132301 21 23 false 1 6 (by decide +kernel),MirrorLayer.mirror 0x8a7a576bab077925574668785624022301 0xa8a775b6ba709752756486876542203210 s294 (by decide +kernel),MirrorLayer.mirror 0x7b577b077a685925574668785624022301 0xb775b770a7869552756486876542203210 s253 (by decide +kernel),MirrorLayer.mirror 0x56a8477b277a7906486889672445022301 0x658a74b772a79760848698764254203210 s276 (by decide +kernel),trivial⟩

theorem s414 : Excludes 12 6 26 0x151a4a1bab7957184668785641132301 :=
  LayerReplay.replay validSix complete 0x151a4a1bab7957184668785641132301 0 [(57,0x0,0x151a4a1bab397957184668785641132301),(59,0x0,0x3b151a4a1bab7957184668785641132301),(107,0x8a6a574738271505,0x191b9b24b64aab04494668785624022301),(155,0x8b796b584b36231601,0xb8ba756ba5ba9752756486876542203210)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,4,10,false,[]),(87,4,5,false,[5]),(89,4,10,false,[]),(90,4,5,false,[]),(103,5,7,false,[6]),(105,21,22,true,[9]),(106,21,23,true,[10]),(122,5,7,false,[7]),(154,4,26,true,[10,11])]
    (by decide +kernel) ⟨s199,s201,s246,MirrorLayer.mirror 0x8bab57b65aab7925574668785624022301 0xb8ba756ba5ba9752756486876542203210 s295 (by decide +kernel),trivial⟩

theorem s415 : Excludes 12 6 26 0x3b1a4a1bab7957184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b1a4a1bab7957184668785641132301 0 [(21,0x0,0x3b151a4a1bab7957184668785641132301),(57,0x8b7968564837231b01,0xba75a5ba70978652756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(19,16,16,false,[]),(22,4,10,false,[1]),(23,16,16,false,[1]),(25,4,10,false,[1]),(35,16,4,false,[]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(54,16,16,true,[6]),(55,16,18,false,[]),(58,16,16,false,[]),(103,5,7,false,[5,6]),(105,21,22,true,[9]),(106,21,23,true,[10]),(122,5,7,false,[5,7]),(154,4,26,true,[10])]
    (by decide +kernel) ⟨s201,MirrorLayer.mirror 0xab575aab07796825574668785624022301 0xba75a5ba70978652756486876542203210 s261 (by decide +kernel),trivial⟩

theorem s416 : Excludes 12 6 26 0x6b1a4a1bab7957184668785641132301 :=
  LayerReplay.replay validSix complete 0x6b1a4a1bab7957184668785641132301 0 [(21,0x8a6a574738271505,0x191b9b24b64aab04494668785624022301),(57,0x0,0x6b1a4a1bab397957184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(22,4,10,false,[1]),(23,4,4,false,[1]),(25,4,10,false,[1]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(103,5,7,false,[5,6]),(105,21,22,true,[9]),(106,21,23,false,[]),(122,5,7,false,[5,7]),(154,4,26,true,[10])]
    (by decide +kernel) ⟨s246,s200,trivial⟩

theorem s417 : Excludes 12 6 26 0x9b1a4a1bab7957184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b1a4a1bab7957184668785641132301 0 [(21,0x8b796b584b36231601,0xb8ba756ba5ba9752756486876542203210),(57,0x8b7968564837231b01,0xba75a5ba70978652756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(22,4,10,false,[1]),(23,4,4,false,[1]),(25,4,10,false,[1]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(103,5,7,false,[5,6]),(105,21,22,true,[9]),(106,21,23,true,[10]),(121,20,21,false,[]),(122,5,7,false,[5,7]),(154,21,22,false,[])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x8bab57b65aab7925574668785624022301 0xb8ba756ba5ba9752756486876542203210 s295 (by decide +kernel),MirrorLayer.mirror 0xab575aab07796825574668785624022301 0xba75a5ba70978652756486876542203210 s261 (by decide +kernel),trivial⟩

theorem s418 : Excludes 12 6 26 0x393717491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x393717491a9a57184668785641132301 0 [(53,0x0,0x35393717491a9a57184668785641132301),(106,0x0,0x6a393717491a9a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(19,4,9,false,[1]),(22,5,7,false,[1,5]),(25,16,16,false,[]),(27,5,7,false,[1,5]),(35,2,3,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(54,4,9,false,[3]),(59,4,9,false,[3]),(105,20,21,true,[9,10]),(107,21,23,true,[11]),(155,4,25,true,[10,11])]
    (by decide +kernel) ⟨s202,s203,trivial⟩

theorem s419 : Excludes 12 6 26 0x3b3717491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b3717491a9a57184668785641132301 0 [(57,0,0x393b3717491a9a57184668785641132301),(106,0x0,0x6a3b3717491a9a57184668785641132301),(171,0x9a8b796856483b231901,0x75b7709795a98652756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(19,5,7,false,[1,5]),(22,5,7,false,[1,5]),(25,5,7,false,[1,5]),(27,16,16,false,[]),(35,2,3,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(54,21,23,true,[6]),(105,21,23,true,[9]),(107,16,21,true,[11]),(155,4,25,true,[10,11])]
    (by decide +kernel) ⟨charge validSix 0x393b3717491a9a57184668785641132301 21 23 false 3 6 (by decide +kernel),s204,MirrorLayer.mirror 0x577b0779599a6825574668785624022301 0x75b7709795a98652756486876542203210 s290 (by decide +kernel),trivial⟩

theorem s420 : Excludes 12 6 26 0x6a3717491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x6a3717491a9a57184668785641132301 0 [(57,0x0,0x6a393717491a9a57184668785641132301),(59,0x0,0x6a3b3717491a9a57184668785641132301),(107,0x0,0x6b6a3717491a9a57184668785641132301),(155,0x0,0x9b6a3717491a9a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(19,16,16,false,[]),(22,5,7,false,[1,5]),(25,5,7,false,[1,5]),(27,5,7,false,[1,5]),(35,2,3,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(54,21,23,true,[6]),(105,21,23,false,[])]
    (by decide +kernel) ⟨s203,s204,s205,s206,trivial⟩

theorem s421 : Excludes 12 6 26 0x9b3717491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b3717491a9a57184668785641132301 0 [(89,0x0,0x599b3717491a9a57184668785641132301),(106,0x0,0x9b6a3717491a9a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(19,16,16,false,[]),(22,5,7,false,[1,5]),(25,16,16,false,[1]),(27,5,7,false,[1,5]),(35,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[2]),(43,2,3,false,[2]),(54,21,23,true,[6]),(57,4,9,false,[3]),(59,4,25,true,[10,11]),(105,4,9,false,[6]),(107,21,23,true,[11])]
    (by decide +kernel) ⟨s207,s206,trivial⟩

theorem s422 : Excludes 12 6 26 0x9b3a17491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b3a17491a9a57184668785641132301 0 [(89,0x0,0x599b3a17491a9a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(19,16,16,false,[]),(22,5,7,false,[1,5]),(25,16,16,false,[1]),(27,5,7,false,[1,5]),(35,16,4,false,[]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[2]),(43,2,3,false,[2]),(54,16,16,true,[6]),(55,16,18,false,[]),(57,16,16,false,[]),(59,16,18,true,[11]),(103,20,21,true,[7]),(105,4,9,false,[6]),(107,21,23,true,[11]),(121,4,9,false,[7]),(123,4,25,true,[11])]
    (by decide +kernel) ⟨s208,trivial⟩

theorem s423 : Excludes 12 6 26 0x6b6a17491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x6b6a17491a9a57184668785641132301 0 [(55,0x0,0x6b6a3717491a9a57184668785641132301),(59,0x9a675745362705,0x1319696bab684a04494668785624022301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(22,4,4,false,[1]),(25,5,7,false,[1,5]),(27,5,7,false,[1,5]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(103,5,11,false,[5,6]),(105,5,11,false,[5,6]),(121,21,22,true,[9]),(123,16,21,true,[3,11]),(155,21,23,false,[])]
    (by decide +kernel) ⟨s205,s245,trivial⟩

theorem s424 : Excludes 12 6 26 0x9b6a17491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b6a17491a9a57184668785641132301 0 [(55,0x0,0x9b6a3717491a9a57184668785641132301),(89,0x0,0x599b6a17491a9a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(22,5,7,false,[1,5]),(25,4,4,false,[1]),(27,5,7,false,[1,5]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(103,20,21,true,[7]),(105,4,9,false,[6]),(107,25,26,true,[11]),(121,4,9,false,[7]),(123,4,25,true,[11])]
    (by decide +kernel) ⟨s206,s209,trivial⟩

theorem s425 : Excludes 12 6 26 0x599b17491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x599b17491a9a57184668785641132301 0 [(55,0x0,0x599b3717491a9a57184668785641132301),(58,0x0,0x599b3a17491a9a57184668785641132301),(106,0x0,0x599b6a17491a9a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(22,5,7,false,[1]),(25,4,4,false,[1]),(27,5,7,false,[1]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(103,20,21,true,[7,10]),(105,4,9,false,[]),(107,21,23,true,[11]),(121,4,9,false,[]),(123,4,25,true,[10,11]),(155,4,5,false,[])]
    (by decide +kernel) ⟨s207,s208,s209,trivial⟩

theorem s426 : Excludes 12 6 26 0x3a1519491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a1519491a9a57184668785641132301 0 [(91,0xab8a6a5b4a35231601,0xb8a8a9506a95a952756486876542203210),(123,0xab9a,0x3b151a4a1bab7957184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,16,4,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(53,16,18,false,[]),(54,16,16,true,[6]),(55,16,18,false,[]),(57,16,16,false,[]),(59,16,18,true,[11]),(86,4,9,false,[]),(87,4,9,false,[]),(89,16,5,false,[]),(103,21,23,true,[7]),(105,21,23,true,[9]),(107,21,23,true,[11]),(121,25,26,true,[9]),(155,25,26,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x8b8a9a05a6599a25574668785624022301 0xb8a8a9506a95a952756486876542203210 s296 (by decide +kernel),s201,trivial⟩

theorem s427 : Excludes 12 6 26 0x5b1519491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x5b1519491a9a57184668785641132301 0 [(5,0x0,0x55b1519491a9a57184668785641132301),(37,0x1202,0x55b1519491a9a57184668785641132301),(58,0xab8a6a5b4a35231601,0xb8a8a9506a95a952756486876542203210),(59,0x0,0x3b5b1519491a9a57184668785641132301),(106,0xab9a7967594b38231801,0x96b6ba5495a98652756486876542203210),(171,0x8a6a5b4a36231601,0x85b8a8a96a95a952756486876542203210)] [] [(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[]),(103,21,23,true,[7]),(105,21,23,true,[9]),(107,21,23,true,[11]),(121,25,26,true,[9,10]),(123,25,27,true,[10,11]),(155,25,26,true,[10,11])]
    (by decide +kernel) ⟨s210,s210,MirrorLayer.mirror 0x8b8a9a05a6599a25574668785624022301 0xb8a8a9506a95a952756486876542203210 s296 (by decide +kernel),s211,MirrorLayer.mirror 0x696bab45599a6825574668785624022301 0x96b6ba5495a98652756486876542203210 s266 (by decide +kernel),MirrorLayer.mirror 0x588b8a9aa6599a25574668785624022301 0x85b8a8a96a95a952756486876542203210 s298 (by decide +kernel),trivial⟩

theorem s428 : Excludes 12 6 26 0x6a1519491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x6a1519491a9a57184668785641132301 0 [(86,0xab9a79594b38231801,0x96b6ba5495a98652756486876542203210),(91,0xab9a7967594b38231801,0x96b6ba5495a98652756486876542203210),(107,0xab8a6a584b36231601,0xa5b8b9546a95a952756486876542203210),(123,0xab9a8a6a574738271505,0x191b9b24b64aab04494668785624022301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(87,4,9,false,[]),(89,4,5,false,[]),(103,21,23,true,[7]),(105,21,23,false,[]),(121,25,26,true,[9]),(155,25,26,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x696bab45599a6825574668785624022301 0x96b6ba5495a98652756486876542203210 s266 (by decide +kernel),MirrorLayer.mirror 0x696bab45599a6825574668785624022301 0x96b6ba5495a98652756486876542203210 s266 (by decide +kernel),MirrorLayer.mirror 0x5a8b9b45a6599a25574668785624022301 0xa5b8b9546a95a952756486876542203210 s268 (by decide +kernel),s246,trivial⟩

theorem s429 : Excludes 12 6 26 0x3a151b491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a151b491a9a57184668785641132301 0 [(121,0x79594514,0x599b3a17491a9a57184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,16,4,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(53,16,18,false,[]),(54,16,16,true,[6]),(55,16,18,false,[]),(57,16,16,false,[]),(59,16,18,true,[11]),(86,5,11,false,[5]),(87,5,11,false,[5]),(89,5,11,false,[5]),(91,16,5,false,[]),(103,21,23,true,[7]),(105,21,23,true,[9]),(107,20,21,true,[11]),(123,25,27,true,[11]),(155,25,27,true,[11])]
    (by decide +kernel) ⟨s208,trivial⟩

theorem s430 : Excludes 12 6 26 0x6a151b491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x6a151b491a9a57184668785641132301 0 [(121,0x79594514,0x599b6a17491a9a57184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(86,5,11,false,[5]),(87,5,11,false,[5]),(89,5,11,false,[5]),(91,4,5,false,[]),(103,21,23,true,[7]),(105,21,23,false,[]),(107,20,21,true,[11]),(123,25,27,true,[11]),(155,25,27,true,[11])]
    (by decide +kernel) ⟨s209,trivial⟩

theorem s431 : Excludes 12 6 26 0x3aab3979499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x3aab3979499a57184668785641132301 0 [(53,0x0,0x353aab3979499a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(18,16,21,false,[]),(22,21,23,true,[6]),(23,16,18,false,[]),(26,16,4,true,[10]),(38,2,3,false,[2]),(39,16,16,false,[2]),(42,2,3,false,[2]),(103,4,9,false,[6]),(106,21,22,true,[10]),(122,16,16,false,[])]
    (by decide +kernel) ⟨s212,trivial⟩

theorem s432 : Excludes 12 6 26 0x599b3a7a499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x599b3a7a499a57184668785641132301 0 [(25,0x9b4515,0x3a7a5b4557141a19184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,16,21,false,[]),(19,4,25,false,[]),(22,21,23,true,[6]),(23,16,18,false,[]),(27,25,26,true,[11]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[2]),(43,2,3,false,[2]),(54,16,25,true,[6]),(55,16,16,false,[]),(57,16,4,false,[]),(59,16,25,true,[11]),(103,5,7,false,[6]),(105,4,9,false,[]),(107,21,23,true,[11]),(121,16,18,false,[7]),(123,5,7,false,[7]),(155,16,5,false,[])]
    (by decide +kernel) ⟨s141,trivial⟩

theorem s433 : Excludes 12 6 26 0x37171b9b499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x37171b9b499a57184668785641132301 0 [(89,0xab,0x599b3717491a9a57184668785641132301),(107,0x0,0x6b37171b9b499a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(19,16,16,false,[]),(22,5,7,false,[1,5]),(25,16,16,false,[1]),(26,5,7,false,[1,5]),(35,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[2]),(42,2,3,false,[2]),(54,21,23,true,[6]),(57,4,9,false,[3]),(58,4,27,true,[10,11]),(105,4,9,false,[6]),(106,21,23,true,[10]),(154,0,1,false,[0])]
    (by decide +kernel) ⟨s207,s213,trivial⟩

theorem s434 : Excludes 12 6 26 0x3b171b9b499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b171b9b499a57184668785641132301 0 [(89,0xab,0x599b3a17491a9a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(19,16,16,false,[]),(22,5,7,false,[1,5]),(25,16,16,false,[1]),(26,5,7,false,[1,5]),(35,16,4,false,[]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[2]),(42,2,3,false,[2]),(54,16,16,true,[6]),(55,16,18,false,[]),(57,16,16,false,[]),(58,16,18,true,[10]),(103,20,21,true,[7]),(105,4,9,false,[6]),(106,21,23,true,[10]),(121,20,21,false,[]),(122,4,27,true,[10]),(154,0,1,false,[0])]
    (by decide +kernel) ⟨s208,trivial⟩

theorem s435 : Excludes 12 6 26 0x6b171b9b499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x6b171b9b499a57184668785641132301 0 [(55,0x0,0x6b37171b9b499a57184668785641132301),(89,0xab,0x599b6a17491a9a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(22,5,7,false,[1,5]),(25,4,4,false,[1]),(26,5,7,false,[1,5]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(103,20,21,true,[7]),(105,4,9,false,[6]),(106,25,26,true,[10]),(121,20,21,false,[]),(122,4,27,true,[10]),(154,0,1,false,[0])]
    (by decide +kernel) ⟨s213,s209,trivial⟩

theorem s436 : Excludes 12 6 26 0x593b1b9b499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x593b1b9b499a57184668785641132301 0 [(23,0xab,0x599b3a17491a9a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(19,16,16,false,[]),(22,21,23,true,[6]),(25,4,9,false,[1]),(26,25,26,true,[10]),(35,16,4,false,[]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[2]),(42,2,3,false,[2]),(54,16,16,true,[6]),(55,16,18,false,[]),(57,16,18,false,[]),(58,16,18,true,[10]),(103,21,23,true,[7]),(105,4,9,false,[]),(106,21,23,true,[10]),(121,4,9,false,[]),(122,25,26,true,[10]),(154,4,5,false,[])]
    (by decide +kernel) ⟨s208,trivial⟩

theorem s437 : Excludes 12 6 26 0x6b591b9b499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x6b591b9b499a57184668785641132301 0 [(23,0xab,0x599b6a17491a9a57184668785641132301),(105,0x78675745382705,0x491b9b24b64aab04494668785624022301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(22,21,23,false,[]),(25,4,9,false,[1]),(26,25,26,true,[10]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(103,21,23,true,[7]),(106,25,26,true,[10]),(121,4,9,false,[]),(122,25,26,true,[10]),(154,4,5,false,[])]
    (by decide +kernel) ⟨s209,s247,trivial⟩

theorem s438 : Excludes 12 6 26 0x119599b499a57184668785641132301 :=
  ChargeStep.useChild 0x119599b499a57184668785641132301 0x984549099b24a6499a4668785624022301 0xab9b79675747362715 19 (by decide +kernel) (s230)

theorem s439 : Excludes 12 6 26 0x3919599b499a57184668785641132301 :=
  ChargeStep.useChild 0x3919599b499a57184668785641132301 0x984549099b24a6499a4668785624022301 0xab89796757473b271505 1 (by decide +kernel) (s230)

theorem s440 : Excludes 12 6 26 0x7b19599b499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x7b19599b499a57184668785641132301 0 [(1,0xab9b4515,0x57a5b4557141a19184668785641132301),(18,0xab9b45251202,0x57a5b4557141a19184668785641132301),(57,0x0,0x397b19599b499a57184668785641132301),(59,0xab9b4515,0x3a7a5b4557141a19184668785641132301)] [] [(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(22,4,5,false,[1]),(23,4,4,false,[1]),(26,4,5,false,[]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(103,5,7,false,[6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,5,7,false,[7]),(122,5,7,false,[7]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s140,s140,s214,s141,trivial⟩

theorem s441 : Excludes 12 6 26 0xab19599b499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0xab19599b499a57184668785641132301 0 [(1,0xab9b6a5b4a382308,0x8185b896b6a6a952756486876542203210),(18,0xab9b6a5b4a281803,0x8185b896b6a6a952756486876542203210),(57,0x0,0x39ab19599b499a57184668785641132301),(59,0x0,0x3bab19599b499a57184668785641132301),(155,0x9a6a5b4a38231801,0x6585b896b6a6a952756486876542203210)] [] [(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(22,4,5,false,[1]),(23,4,5,false,[1]),(26,4,5,false,[]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,true,[3]),(122,25,26,true,[10,11]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x18588b696b6a9a25574668785624022301 0x8185b896b6a6a952756486876542203210 s299 (by decide +kernel),MirrorLayer.mirror 0x18588b696b6a9a25574668785624022301 0x8185b896b6a6a952756486876542203210 s299 (by decide +kernel),s215,s216,MirrorLayer.mirror 0x56588b696b6a9a25574668785624022301 0x6585b896b6a6a952756486876542203210 s300 (by decide +kernel),trivial⟩

theorem s442 : Excludes 12 6 26 0x3bab599b499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x3bab599b499a57184668785641132301 0 [(25,0x0,0x3bab19599b499a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,16,21,false,[]),(19,4,25,false,[]),(22,21,23,true,[6]),(23,16,18,false,[]),(26,25,26,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[2]),(42,2,3,false,[2]),(54,16,25,true,[6]),(55,16,25,true,[7]),(57,16,5,false,[]),(58,16,16,false,[]),(103,21,23,true,[7]),(105,4,9,false,[]),(106,21,23,true,[10]),(121,4,9,false,[]),(122,25,26,true,[10]),(154,4,5,false,[])]
    (by decide +kernel) ⟨s216,trivial⟩

theorem s443 : Excludes 12 6 26 0x599a3bab499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x599a3bab499a57184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,16,21,false,[]),(19,4,25,false,[]),(22,21,23,true,[6]),(23,16,18,false,[]),(25,5,9,false,[1]),(26,25,26,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[2]),(42,2,3,false,[2]),(54,16,25,true,[6]),(55,16,25,true,[7]),(57,16,5,false,[]),(58,16,4,false,[]),(103,21,23,true,[7]),(105,16,9,false,[]),(106,21,23,true,[10]),(121,16,9,false,[]),(122,25,26,true,[10]),(154,16,5,false,[])]
    (by decide +kernel) trivial

theorem s444 : Excludes 12 6 26 0x393a7aab499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x393a7aab499a57184668785641132301 0 [(53,0x0,0x35393a7aab499a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(18,16,21,false,[]),(19,4,9,false,[1]),(22,21,23,true,[6]),(25,16,4,true,[9]),(35,16,21,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(54,4,9,false,[3]),(105,21,22,true,[9])]
    (by decide +kernel) ⟨s217,trivial⟩

theorem s445 : Excludes 12 6 26 0x3aab4739799a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x3aab4739799a57184668785641132301 0 [(53,0x0,0x353aab4739799a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(18,16,21,false,[]),(22,21,23,true,[6]),(23,16,18,false,[]),(26,16,4,true,[10]),(38,2,3,false,[2]),(39,16,4,false,[2]),(42,2,3,false,[2]),(103,16,9,false,[]),(106,21,22,true,[10]),(122,16,4,false,[])]
    (by decide +kernel) ⟨s218,trivial⟩

theorem s446 : Excludes 12 6 26 0x343aab39799a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x343aab39799a57184668785641132301 0 [(69,0x0,0x353aab39799a4557184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(10,0,1,false,[0]),(18,16,21,false,[]),(20,16,11,false,[]),(22,21,23,true,[6]),(26,16,4,true,[10]),(36,2,3,false,[2]),(38,2,3,false,[2]),(42,2,3,false,[2]),(70,16,11,false,[]),(74,0,1,false,[0]),(106,21,22,true,[10])]
    (by decide +kernel) ⟨s198,trivial⟩

theorem s447 : Excludes 12 6 26 0x353aab39799a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x353aab39799a57184668785641132301 0 [(69,0x0,0x353aab39799a4557184668785641132301),(71,0x0,0x353aab4739799a57184668785641132301)] [] [(1,0,1,false,[0,4]),(2,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(10,0,1,false,[0,4]),(18,16,21,false,[]),(21,5,11,false,[1]),(22,21,23,true,[6]),(26,16,21,true,[10]),(37,16,21,false,[2]),(38,2,3,false,[2,4]),(42,2,3,false,[2,4]),(86,16,11,false,[]),(90,16,16,false,[]),(106,21,22,true,[10])]
    (by decide +kernel) ⟨s198,s218,trivial⟩

theorem s448 : Excludes 12 6 26 0x599b473a7a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x599b473a7a9a57184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,16,21,false,[]),(19,4,25,false,[]),(22,21,23,true,[6]),(23,16,18,false,[]),(25,5,9,false,[1]),(27,25,26,true,[11]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[2]),(43,2,3,false,[2]),(54,16,25,true,[6]),(55,16,4,false,[]),(57,16,16,false,[]),(59,16,25,true,[11]),(103,5,7,false,[]),(105,16,9,false,[]),(107,21,23,true,[11]),(121,16,18,false,[7]),(123,25,26,true,[11]),(155,16,5,false,[])]
    (by decide +kernel) trivial

theorem s449 : Excludes 12 6 26 0x133b7b477a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x133b7b477a9a57184668785641132301 0 [(25,0,0x19133b7b477a9a57184668785641132301),(21,0x0,0x15133b7b477a9a57184668785641132301),(58,0xab9a897b69584937231601,0x756560b69697a952756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(18,2,3,false,[1]),(22,21,23,true,[6]),(23,16,18,false,[]),(35,16,21,false,[]),(38,2,3,false,[2]),(39,16,16,false,[2]),(41,2,3,false,[2]),(54,16,21,true,[6]),(55,16,16,false,[]),(57,16,27,true,[9]),(103,5,6,false,[5,6]),(105,21,23,true,[9]),(121,16,18,false,[7])]
    (by decide +kernel) ⟨charge validSix 0x19133b7b477a9a57184668785641132301 21 23 false 1 6 (by decide +kernel),s219,MirrorLayer.mirror 0x5756066b69799a25574668785624022301 0x756560b69697a952756486876542203210 s301 (by decide +kernel),trivial⟩

theorem s450 : Excludes 12 6 26 0x393b7b477a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x393b7b477a9a57184668785641132301 0 [(53,0x0,0x35393b7b477a9a57184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(18,16,21,false,[]),(22,21,23,true,[6]),(23,16,18,false,[]),(25,16,27,true,[9]),(38,2,3,false,[2]),(39,16,16,false,[2]),(41,2,3,false,[2]),(103,5,6,false,[5,6]),(105,16,27,true,[9]),(121,16,16,false,[])]
    (by decide +kernel) ⟨s220,trivial⟩

theorem s451 : Excludes 12 6 26 0x577a9b1bab4559184668785641132301 :=
  LayerReplay.replay validSix complete 0x577a9b1bab4559184668785641132301 0 [(23,0x897967574538271405,0x491b9b24b64aab04494668785624022301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(22,21,23,true,[6]),(25,25,26,true,[9]),(26,26,27,true,[10]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(103,5,6,false,[6]),(105,21,23,true,[9]),(106,21,10,false,[]),(121,7,8,false,[]),(122,4,5,false,[]),(154,25,26,true,[10])]
    (by decide +kernel) ⟨s247,trivial⟩

theorem s452 : Excludes 12 6 26 0x191b1a7a9a4557384668785641132301 :=
  LayerReplay.replay validSix complete 0x191b1a7a9a4557384668785641132301 0 [(21,0x0,0x15191b1a7a9a4557384668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,16,25,false,[]),(53,16,16,false,[]),(54,16,4,false,[]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,16,16,true,[11]),(87,16,18,false,[5]),(89,16,16,false,[5]),(91,4,5,false,[5]),(103,5,7,false,[6]),(105,21,23,true,[9]),(107,16,18,true,[11]),(121,5,7,false,[7]),(123,16,18,false,[]),(155,16,18,false,[])]
    (by decide +kernel) ⟨s222,trivial⟩

theorem s453 : Excludes 12 6 26 0x3bab599b9a4557384668785641132301 :=
  LayerReplay.replay validSix complete 0x3bab599b9a4557384668785641132301 0 [(57,0x89685b4839231201,0x96b6ba95b9a98650756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,16,16,false,[]),(19,16,18,true,[3]),(22,5,6,false,[]),(23,16,18,true,[7]),(25,5,9,false,[]),(26,16,18,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(54,21,23,true,[6]),(55,16,25,false,[]),(58,16,21,false,[]),(103,21,23,true,[7]),(105,16,9,false,[]),(106,21,23,true,[10]),(121,4,9,false,[]),(122,25,26,true,[10]),(154,16,9,false,[9])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x696bab599b9a6805574668785624022301 0x96b6ba95b9a98650756486876542203210 s281 (by decide +kernel),trivial⟩

theorem s454 : Excludes 12 6 26 0x3bab599b499a57384668785641132301 :=
  LayerReplay.replay validSix complete 0x3bab599b499a57384668785641132301 0 [(57,0x89685b4839231201,0x96b6ba95b9a98650756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,16,16,false,[]),(19,16,18,true,[3]),(22,5,6,false,[]),(23,16,18,true,[7]),(25,16,18,true,[9]),(26,16,18,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[2]),(42,2,3,false,[2]),(54,21,23,true,[6]),(55,16,25,false,[]),(58,16,21,false,[]),(103,21,23,true,[7]),(105,4,9,false,[]),(106,21,23,true,[10]),(121,4,9,false,[]),(122,25,26,true,[10]),(154,4,5,false,[])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x696bab599b9a6805574668785624022301 0x96b6ba95b9a98650756486876542203210 s281 (by decide +kernel),trivial⟩

theorem s455 : Excludes 12 6 26 0x599a3bab499a57384668785641132301 :=
  LayerReplay.replay validSix complete 0x599a3bab499a57384668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,16,16,false,[]),(19,16,18,true,[3]),(22,5,6,false,[]),(23,16,18,true,[7]),(25,5,9,false,[1]),(26,16,18,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[2]),(42,2,3,false,[2]),(54,21,23,true,[6]),(55,16,25,false,[]),(57,5,9,false,[3]),(58,4,25,true,[10]),(103,21,23,true,[7]),(105,16,9,false,[]),(106,21,23,true,[10]),(121,16,9,false,[]),(122,25,26,true,[10]),(154,16,5,false,[])]
    (by decide +kernel) trivial

theorem s456 : Excludes 12 6 26 0x577a3bab59499a384668785641132301 :=
  LayerReplay.replay validSix complete 0x577a3bab59499a384668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,16,16,false,[]),(19,16,18,true,[3]),(22,5,6,false,[]),(23,5,7,false,[1]),(25,16,18,true,[9]),(26,16,18,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(54,21,23,true,[6]),(55,16,4,false,[]),(57,25,26,true,[9]),(58,25,27,true,[10]),(103,5,6,false,[6]),(105,21,23,true,[9]),(106,21,11,false,[]),(121,16,7,false,[]),(122,16,5,false,[]),(154,25,26,true,[10])]
    (by decide +kernel) trivial

theorem s457 : Excludes 12 6 26 0x186b3bab397945574668785641132301 :=
  LayerReplay.replay validSix complete 0x186b3bab397945574668785641132301 0 [(19,0xab8a7967564835231a01,0xa55274a7ba709786756486876542203210),(26,0x9a8b796756483a231b01,0xb55274a7ba709786756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(18,16,21,false,[]),(21,16,18,false,[]),(22,21,23,true,[6]),(23,16,18,false,[]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,16,26,false,[2]),(42,2,3,false,[2]),(53,16,18,false,[3]),(54,21,23,false,[]),(55,16,26,false,[]),(58,16,25,false,[]),(86,0,4,false,[0]),(87,16,18,false,[5]),(90,16,16,false,[5]),(103,5,7,false,[6]),(106,21,23,false,[]),(122,16,18,false,[7])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x5a25477aab077968574668785624022301 0xa55274a7ba709786756486876542203210 s302 (by decide +kernel),MirrorLayer.mirror 0x5b25477aab077968574668785624022301 0xb55274a7ba709786756486876542203210 s303 (by decide +kernel),trivial⟩

theorem s458 : Excludes 12 6 26 0x353aab39799a45574668785641132301 :=
  LayerReplay.replay validSix complete 0x353aab39799a45574668785641132301 0 [(24,0x0,0x353aab39799a4557184668785641132301),(139,0x897a6b564b38231201,0xb6b795b970a7a986756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(10,0,1,false,[0]),(18,16,16,false,[]),(21,5,11,false,[]),(22,5,6,false,[]),(26,16,16,true,[10]),(37,2,3,false,[2]),(38,2,3,false,[2]),(42,2,3,false,[2]),(86,16,11,false,[]),(90,16,4,false,[]),(106,21,22,true,[8,10])]
    (by decide +kernel) ⟨s198,MirrorLayer.mirror 0x6b7b599b077a9a68574668785624022301 0xb6b795b970a7a986756486876542203210 s304 (by decide +kernel),trivial⟩

theorem s459 : Excludes 12 6 26 0x8b3aab39799a45574668785641132301 :=
  LayerReplay.replay validSix complete 0x8b3aab39799a45574668785641132301 0 [(53,0x897a6b564b38231201,0xb6b795b970a7a986756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(8,0,1,false,[0]),(10,0,1,false,[0]),(18,16,16,false,[]),(21,16,5,false,[]),(22,5,6,false,[5]),(24,16,18,true,[8]),(26,16,16,true,[10]),(37,16,4,false,[2]),(38,2,3,false,[2]),(40,2,3,false,[2]),(42,2,3,false,[2]),(88,16,25,false,[]),(90,16,4,false,[]),(104,4,25,false,[]),(106,21,22,true,[10]),(138,4,25,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x6b7b599b077a9a68574668785624022301 0xb6b795b970a7a986756486876542203210 s304 (by decide +kernel),trivial⟩

theorem s460 : Excludes 12 6 26 0x3b1a3a7a473979574668785641132301 :=
  LayerReplay.replay validSix complete 0x3b1a3a7a473979574668785641132301 0 [(53,0x0,0x353b1a3a7a473979574668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(11,0,1,false,[0]),(18,16,25,false,[]),(19,16,18,false,[]),(22,21,23,true,[6,8]),(23,16,18,false,[]),(27,16,25,true,[11]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(43,2,3,false,[2]),(54,21,23,true,[6,8]),(55,16,18,false,[3]),(103,4,9,false,[6]),(107,21,23,true,[8,11]),(123,16,4,false,[])]
    (by decide +kernel) ⟨s223,trivial⟩

theorem s461 : Excludes 12 6 26 0x353aab3979499a574668785641132301 :=
  LayerReplay.replay validSix complete 0x353aab3979499a574668785641132301 0 [(24,0x0,0x353aab3979499a57184668785641132301),(139,0xab9a896b584b3a231201,0xb8b695b96076a6a9756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(18,16,16,false,[]),(21,5,11,false,[1]),(22,5,6,false,[]),(23,4,9,false,[1]),(26,16,16,true,[10]),(37,16,11,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(42,2,3,false,[2]),(86,16,11,false,[]),(87,16,11,false,[5]),(90,16,16,false,[]),(103,4,9,false,[6]),(106,21,22,true,[8,10]),(122,16,16,false,[])]
    (by decide +kernel) ⟨s212,MirrorLayer.mirror 0x8b6b599b06676a9a574668785624022301 0xb8b695b96076a6a9756486876542203210 s305 (by decide +kernel),trivial⟩

theorem s462 : Excludes 12 6 26 0x8b3aab3979499a574668785641132301 :=
  LayerReplay.replay validSix complete 0x8b3aab3979499a574668785641132301 0 [(53,0xab9a896b584b3a231201,0xb8b695b96076a6a9756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(8,0,1,false,[0]),(10,0,1,false,[0]),(18,16,16,false,[]),(22,5,6,false,[5]),(23,4,9,false,[1]),(24,16,18,true,[8]),(26,16,16,true,[10]),(38,2,3,false,[2]),(39,16,16,false,[2]),(40,2,3,false,[2]),(42,2,3,false,[2]),(103,4,9,false,[6]),(104,4,25,false,[]),(106,21,22,true,[10]),(120,0,1,false,[0]),(122,16,16,false,[]),(138,4,25,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x8b6b599b06676a9a574668785624022301 0xb8b695b96076a6a9756486876542203210 s305 (by decide +kernel),trivial⟩

theorem s463 : Excludes 12 6 26 0x35393a7aab499a574668785641132301 :=
  LayerReplay.replay validSix complete 0x35393a7aab499a574668785641132301 0 [(24,0x0,0x35393a7aab499a57184668785641132301),(139,0x9a897b6a574a38231201,0x877670b795b9a6a9756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(18,16,16,false,[]),(21,16,18,true,[5]),(22,5,6,false,[]),(25,16,16,true,[9]),(37,16,11,false,[2,7]),(38,2,3,false,[2]),(41,2,3,false,[2]),(86,4,9,false,[]),(89,16,16,false,[]),(105,21,22,true,[8,9])]
    (by decide +kernel) ⟨s217,MirrorLayer.mirror 0x7867077b599b6a9a574668785624022301 0x877670b795b9a6a9756486876542203210 s306 (by decide +kernel),trivial⟩

theorem s464 : Excludes 12 6 26 0x8b393a7aab499a574668785641132301 :=
  LayerReplay.replay validSix complete 0x8b393a7aab499a574668785641132301 0 [(53,0x9a897b6a574a38231201,0x877670b795b9a6a9756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(8,0,1,false,[0]),(9,0,1,false,[0]),(18,16,16,false,[]),(19,4,9,false,[1]),(22,5,6,false,[5]),(24,16,18,true,[8]),(25,16,16,true,[9]),(35,16,21,false,[2]),(38,2,3,false,[2]),(40,2,3,false,[2]),(41,2,3,false,[2]),(54,4,9,false,[3]),(56,4,21,false,[]),(104,4,25,false,[]),(105,21,22,true,[9]),(137,4,25,true,[9])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x7867077b599b6a9a574668785624022301 0x877670b795b9a6a9756486876542203210 s306 (by decide +kernel),trivial⟩

theorem s465 : Excludes 12 6 26 0x353aab4739799a574668785641132301 :=
  LayerReplay.replay validSix complete 0x353aab4739799a574668785641132301 0 [(24,0x0,0x353aab4739799a57184668785641132301),(139,0xab9a897b6b584b3a231201,0xb8b795b9a670a7a9756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(18,16,16,false,[]),(21,5,11,false,[1]),(22,5,6,false,[]),(23,16,9,false,[]),(26,16,16,true,[10]),(37,16,9,false,[2]),(38,2,3,false,[2]),(39,16,4,false,[2]),(42,2,3,false,[2]),(86,16,11,false,[]),(87,16,9,false,[5]),(90,16,16,false,[]),(103,16,9,false,[]),(106,21,22,true,[8,10]),(122,16,4,false,[])]
    (by decide +kernel) ⟨s218,MirrorLayer.mirror 0x8b7b599b6a077a9a574668785624022301 0xb8b795b9a670a7a9756486876542203210 s307 (by decide +kernel),trivial⟩

theorem s466 : Excludes 12 6 26 0x8b3aab4739799a574668785641132301 :=
  LayerReplay.replay validSix complete 0x8b3aab4739799a574668785641132301 0 [(53,0xab9a897b6b584b3a231201,0xb8b795b9a670a7a9756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(8,0,1,false,[0]),(10,0,1,false,[0]),(18,16,16,false,[]),(22,5,6,false,[5]),(23,16,9,false,[]),(24,16,18,true,[8]),(26,16,16,true,[10]),(38,2,3,false,[2]),(39,16,4,false,[2]),(40,2,3,false,[2]),(42,2,3,false,[2]),(103,16,9,false,[]),(104,4,25,false,[]),(106,21,22,true,[10]),(120,0,1,false,[0]),(122,16,4,false,[]),(138,4,25,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x8b7b599b6a077a9a574668785624022301 0xb8b795b9a670a7a9756486876542203210 s307 (by decide +kernel),trivial⟩

theorem s467 : Excludes 12 6 26 0x8b343aab39799a574668785641132301 :=
  LayerReplay.replay validSix complete 0x8b343aab39799a574668785641132301 0 [(69,0x897a6b564b38231201,0xb6b795b970a7a986756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(8,0,1,false,[0]),(10,0,1,false,[0]),(18,16,16,false,[]),(20,16,11,false,[]),(22,5,6,false,[5]),(24,16,18,true,[8]),(26,16,16,true,[10]),(36,2,3,false,[2]),(38,2,3,false,[2]),(40,2,3,false,[2]),(42,2,3,false,[2]),(70,16,11,false,[]),(72,4,21,false,[]),(74,0,1,false,[0]),(104,4,25,false,[]),(106,21,22,true,[10]),(138,4,25,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x6b7b599b077a9a68574668785624022301 0xb6b795b970a7a986756486876542203210 s304 (by decide +kernel),trivial⟩

theorem s468 : Excludes 12 6 26 0x35393b7b477a9a574668785641132301 :=
  LayerReplay.replay validSix complete 0x35393b7b477a9a574668785641132301 0 [(24,0x0,0x35393b7b477a9a57184668785641132301),(26,0xab9b,0x353b1a3a7a473979574668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(18,16,16,false,[]),(21,5,9,false,[1]),(22,5,6,false,[]),(23,5,7,false,[]),(25,16,18,true,[9]),(37,16,9,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(41,2,3,false,[2]),(86,16,9,false,[]),(87,16,9,false,[5]),(89,16,5,false,[]),(103,5,6,false,[6]),(105,16,27,true,[9]),(121,16,16,false,[])]
    (by decide +kernel) ⟨s220,s223,trivial⟩

theorem s469 : Excludes 12 6 26 0x1b6b6a9a684a04494668785624022301 :=
  LayerReplay.replay validSix complete 0x1b6b6a9a684a04494668785624022301 1 [(25,0x0,0x191b6b6a9a684a04494668785624022301),(105,0x56,0x591b6b6a9a684a04494668785624022301)] [] [(18,0,2,false,[1]),(19,16,17,true,[3]),(20,0,9,false,[1]),(21,5,6,false,[1]),(22,16,17,false,[]),(23,7,8,false,[1]),(35,0,0,false,[]),(36,0,0,false,[2]),(37,0,2,false,[2]),(38,0,2,false,[2]),(39,0,2,false,[2]),(41,0,2,false,[2]),(52,0,9,false,[3]),(53,5,6,false,[3]),(54,18,19,true,[6]),(55,7,8,false,[3]),(57,18,19,true,[9]),(69,16,17,false,[4]),(70,16,17,false,[4]),(71,16,17,false,[4]),(73,0,0,false,[]),(86,5,6,false,[5]),(87,5,6,false,[5]),(89,5,6,false,[5]),(103,7,8,false,[6]),(121,7,8,false,[7])]
    (by decide +kernel) ⟨s278,s243,trivial⟩

theorem s470 : Excludes 12 6 26 0x696b6a9a684a04494668785624022301 :=
  LayerReplay.replay validSix complete 0x696b6a9a684a04494668785624022301 1 [(27,0x56,0x591b6b6a9a684a04494668785624022301),(38,0x0,0x26696b6a9a684a04494668785624022301),(59,0x5613,0x591b6b6a9a684a04494668785624022301)] [] [(18,0,2,false,[1]),(19,16,17,true,[3]),(20,0,9,false,[1]),(21,5,6,false,[1]),(23,7,8,false,[1]),(25,16,17,true,[9]),(35,0,0,false,[]),(36,0,0,false,[2]),(37,0,2,false,[2]),(39,0,2,false,[2]),(41,0,2,false,[2]),(43,0,2,false,[2]),(52,0,9,false,[3]),(53,5,6,false,[3]),(55,7,8,false,[3]),(57,18,19,true,[9]),(69,0,9,false,[4]),(71,0,9,false,[4]),(73,0,0,false,[]),(75,0,0,false,[]),(87,5,6,false,[5]),(89,5,6,false,[5]),(91,20,23,false,[]),(121,7,8,false,[7]),(123,20,21,false,[]),(155,0,9,false,[4])]
    (by decide +kernel) ⟨s243,s224,s243,trivial⟩

theorem s471 : Excludes 12 6 26 0x19696bab684a04494668785624022301 :=
  LayerReplay.replay validSix complete 0x19696bab684a04494668785624022301 1 [(26,0x9a6956,0x151b6b6a9a684a04494668785624022301),(106,0x9a56,0x591b6b6a9a684a04494668785624022301)] [] [(18,0,2,false,[1]),(19,16,17,true,[3]),(20,0,9,false,[1]),(21,5,6,false,[1]),(22,16,17,false,[]),(23,7,8,false,[1]),(35,0,0,false,[]),(36,0,0,false,[2]),(37,0,2,false,[2]),(38,0,2,false,[2]),(39,0,2,false,[2]),(42,0,2,false,[2]),(52,0,9,false,[3]),(53,5,6,false,[3]),(54,18,19,true,[6]),(55,7,8,false,[3]),(58,18,19,true,[10]),(69,16,17,false,[4]),(70,0,0,false,[]),(71,16,17,false,[4]),(74,0,9,false,[4]),(86,5,6,false,[5]),(87,5,6,false,[5]),(90,5,6,false,[5]),(103,7,8,false,[6]),(122,7,8,false,[7])]
    (by decide +kernel) ⟨s244,s243,trivial⟩

theorem s472 : Excludes 12 6 26 0x6b9b24499a6804494668785624022301 :=
  LayerReplay.replay validSix complete 0x6b9b24499a6804494668785624022301 1 [] [] [(19,16,17,true,[3]),(20,2,9,false,[]),(21,5,6,false,[1]),(22,16,17,true,[6]),(23,7,8,false,[1]),(25,9,10,false,[]),(52,0,9,false,[]),(53,5,6,false,[3]),(54,18,19,true,[6]),(55,7,8,false,[3]),(57,9,10,false,[]),(69,5,6,false,[4]),(70,0,2,false,[]),(71,7,8,false,[4]),(73,0,9,false,[4]),(86,5,6,false,[5]),(87,5,6,false,[5]),(89,5,6,false,[5]),(103,7,8,false,[6]),(105,0,9,false,[]),(121,7,8,false,[7])]
    (by decide +kernel) trivial

theorem s473 : Excludes 12 6 26 0x1b9b454aab6804494668785624022301 :=
  LayerReplay.replay validSix complete 0x1b9b454aab6804494668785624022301 1 [] [] [(18,0,2,false,[1]),(19,16,17,true,[3]),(21,5,6,false,[]),(22,16,17,true,[6]),(23,7,8,false,[1]),(25,16,17,false,[]),(26,16,2,false,[]),(35,0,0,false,[]),(37,0,2,false,[2]),(38,0,2,false,[2]),(39,0,2,false,[2]),(41,0,2,false,[2]),(42,0,2,false,[2]),(53,5,6,false,[]),(54,0,18,true,[6]),(55,7,8,false,[3]),(57,10,11,false,[3]),(58,9,10,false,[]),(86,0,20,false,[]),(87,5,6,false,[5]),(89,5,6,false,[5]),(90,5,6,false,[]),(103,16,17,false,[]),(105,0,9,false,[]),(106,0,10,false,[]),(121,7,8,false,[7]),(122,7,8,false,[7]),(154,9,10,false,[9])]
    (by decide +kernel) trivial

theorem s474 : Excludes 12 6 26 0x8b6a4b24499a04494668785624022301 :=
  LayerReplay.replay validSix complete 0x8b6a4b24499a04494668785624022301 1 [(137,0x0,0x898b6a4b24499a04494668785624022301)] [] [(19,16,17,true,[3]),(20,0,2,false,[1]),(21,5,6,false,[1]),(22,16,17,true,[6]),(23,7,8,false,[1]),(24,16,17,true,[8]),(25,9,10,false,[]),(52,0,2,false,[3]),(53,5,6,false,[3]),(54,0,20,true,[6]),(55,7,8,false,[3]),(56,18,19,true,[8]),(57,9,10,false,[]),(69,0,2,false,[4]),(70,0,2,false,[]),(71,0,2,false,[4]),(72,0,2,false,[]),(73,0,2,false,[]),(86,20,23,false,[]),(87,5,6,false,[5]),(88,5,6,false,[5]),(89,5,6,false,[5]),(103,20,21,false,[]),(104,0,20,true,[8]),(105,0,20,false,[]),(120,7,8,false,[7]),(121,7,8,false,[7])]
    (by decide +kernel) ⟨s279,trivial⟩

theorem s475 : Excludes 12 6 26 0x898b4b24499a04494668785624022301 :=
  LayerReplay.replay validSix complete 0x898b4b24499a04494668785624022301 1 [(105,0x0,0x69898b4b24499a04494668785624022301),(106,0x0,0x898b6a4b24499a04494668785624022301)] [] [(19,16,17,true,[3,6]),(20,0,2,false,[1]),(21,5,6,false,[1]),(23,7,8,false,[1]),(24,16,17,true,[6,8]),(25,16,17,true,[6,9]),(52,0,2,false,[3]),(53,5,6,false,[3]),(55,7,8,false,[3]),(56,18,19,true,[6,8]),(57,18,19,true,[6,9]),(69,0,2,false,[4]),(71,0,2,false,[4]),(72,0,2,false,[]),(73,0,2,false,[]),(87,5,6,false,[5]),(88,4,9,false,[4,5]),(89,5,6,false,[5]),(120,4,9,false,[4,7]),(121,7,8,false,[7])]
    (by decide +kernel) ⟨s280,s279,trivial⟩

theorem s476 : Excludes 12 6 26 0x8b9b6a24499a04494668785624022301 :=
  LayerReplay.replay validSix complete 0x8b9b6a24499a04494668785624022301 1 [] [] [(19,16,17,true,[3]),(20,2,9,false,[]),(21,5,6,false,[1]),(22,16,17,true,[6]),(23,7,8,false,[1]),(24,16,17,true,[8]),(25,9,10,false,[]),(52,0,9,false,[]),(53,5,6,false,[3]),(54,0,20,true,[6]),(55,7,8,false,[3]),(56,18,19,true,[8]),(57,9,10,false,[]),(69,5,6,false,[4]),(70,0,2,false,[]),(71,7,8,false,[4]),(72,0,2,false,[]),(73,0,9,false,[4]),(86,20,23,false,[]),(87,5,6,false,[5]),(88,5,6,false,[5]),(89,5,6,false,[5]),(103,20,21,false,[]),(104,0,25,true,[8]),(105,0,20,false,[]),(120,7,8,false,[7]),(121,7,8,false,[7]),(137,0,21,false,[])]
    (by decide +kernel) trivial

theorem s477 : Excludes 12 6 26 0x1b9b24b64aab04494668785624022301 :=
  LayerReplay.replay validSix complete 0x1b9b24b64aab04494668785624022301 1 [] [] [(19,16,17,true,[3]),(20,0,2,false,[1]),(21,5,6,false,[1]),(23,7,8,false,[1]),(25,16,17,false,[]),(26,16,25,true,[10]),(52,0,2,false,[3]),(53,5,6,false,[3]),(55,7,8,false,[3]),(57,10,11,false,[3]),(58,9,10,false,[]),(69,0,2,false,[4]),(71,0,2,false,[4]),(73,0,2,false,[]),(74,0,2,false,[]),(87,5,6,false,[5]),(89,5,6,false,[5]),(90,5,6,false,[5]),(121,7,8,false,[7]),(122,7,8,false,[7]),(154,9,10,false,[9])]
    (by decide +kernel) trivial

theorem s478 : Excludes 12 6 26 0x1b9b45b64aab04494668785624022301 :=
  LayerReplay.replay validSix complete 0x1b9b45b64aab04494668785624022301 1 [] [] [(18,0,2,false,[1]),(19,16,17,true,[3]),(21,5,6,false,[]),(23,7,8,false,[1]),(25,16,17,false,[]),(26,16,25,true,[10]),(35,0,0,false,[]),(37,0,2,false,[2]),(39,0,2,false,[2]),(41,0,2,false,[2]),(42,0,2,false,[2]),(53,5,6,false,[]),(55,7,8,false,[3]),(57,10,11,false,[3]),(58,9,10,false,[]),(87,5,6,false,[5]),(89,5,6,false,[5]),(90,5,6,false,[]),(121,7,8,false,[7]),(122,7,8,false,[7]),(154,9,10,false,[9])]
    (by decide +kernel) trivial

theorem s479 : Excludes 12 6 26 0x68244a1b9bab04494668785624022301 :=
  LayerReplay.replay validSix complete 0x68244a1b9bab04494668785624022301 1 [] [] [(19,16,17,true,[3]),(20,0,2,false,[1]),(21,5,6,false,[1]),(22,16,17,true,[6]),(23,7,8,false,[1]),(25,16,17,false,[]),(26,16,2,false,[]),(52,0,2,false,[3]),(53,5,6,false,[3]),(54,0,18,true,[6]),(55,7,8,false,[3]),(57,10,11,false,[3]),(58,9,10,false,[]),(69,0,2,false,[4]),(70,0,2,false,[]),(71,0,2,false,[4]),(73,0,2,false,[]),(74,0,2,false,[]),(86,16,17,false,[]),(87,5,6,false,[5]),(89,5,6,false,[5]),(90,5,6,false,[5]),(103,16,17,false,[]),(105,0,9,false,[]),(106,0,10,false,[]),(121,7,8,false,[7]),(122,7,8,false,[7]),(154,9,10,false,[9])]
    (by decide +kernel) trivial

theorem s480 : Excludes 12 6 26 0x8a9a4a1b9bab04494668785624022301 :=
  ChargeStep.useChild 0x8a9a4a1b9bab04494668785624022301 0x458a9a4a1b9bab04494668785624022301 0x0 4 (by decide +kernel) (charge validSix 0x458a9a4a1b9bab04494668785624022301 9 10 false 9 6 (by decide +kernel))

theorem s481 : Excludes 12 6 26 0x454a046b9bab68494668785624022301 :=
  LayerReplay.replay validSix complete 0x454a046b9bab68494668785624022301 1 [] [] [(18,0,2,false,[1]),(19,16,17,true,[3]),(21,5,6,false,[]),(22,16,17,true,[6]),(23,7,8,false,[1]),(25,10,11,false,[1]),(26,9,10,false,[]),(35,0,0,false,[]),(37,0,2,false,[2]),(38,0,2,false,[2]),(39,0,2,false,[2]),(41,0,2,false,[2]),(42,0,2,false,[2]),(53,5,6,false,[]),(54,0,18,true,[6]),(55,7,8,false,[3]),(57,10,11,false,[3]),(58,9,10,false,[]),(86,20,23,false,[]),(87,5,6,false,[5]),(89,5,6,false,[5]),(90,5,6,false,[]),(103,20,21,false,[]),(105,0,9,false,[]),(106,0,10,false,[]),(121,7,8,false,[7]),(122,7,8,false,[7]),(154,9,10,false,[9])]
    (by decide +kernel) trivial

theorem s482 : Excludes 12 6 26 0x454a0489696bab494668785624022301 :=
  LayerReplay.replay validSix complete 0x454a0489696bab494668785624022301 1 [] [] [(18,0,2,false,[1]),(19,16,17,true,[3]),(21,5,6,false,[]),(22,10,11,false,[1]),(23,7,8,false,[1]),(24,16,17,true,[8]),(26,9,10,false,[]),(35,0,0,false,[]),(37,0,2,false,[2]),(38,0,2,false,[2]),(39,0,2,false,[2]),(40,0,2,false,[2]),(42,0,2,false,[2]),(53,5,6,false,[]),(54,10,11,false,[3]),(55,7,8,false,[3]),(56,0,0,true,[8]),(58,9,10,false,[]),(86,5,6,false,[5]),(87,5,6,false,[5]),(88,0,25,false,[]),(90,5,6,false,[]),(103,7,8,false,[6]),(104,0,21,false,[]),(106,9,10,false,[6]),(120,0,25,false,[]),(122,7,8,false,[7]),(138,0,10,false,[])]
    (by decide +kernel) trivial

theorem s483 : Excludes 12 6 26 0x66b69799a5925574668785624022301 :=
  LayerReplay.replay validSix complete 0x66b69799a5925574668785624022301 1 [(138,0xab897a6b59463b2b1808,0xb3b774a75175a191816486876514313210)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,2,5,false,[]),(22,10,11,false,[7]),(27,16,17,true,[11]),(52,5,6,false,[3]),(53,0,5,false,[]),(54,10,11,false,[7]),(59,0,0,true,[11]),(69,4,5,false,[4]),(70,5,6,false,[4]),(75,5,6,false,[4]),(86,4,5,false,[5]),(91,0,2,false,[]),(107,0,0,false,[])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x3b7b477a15571a19184668785641132301 0xb3b774a75175a191816486876514313210 s149 (by decide +kernel),trivial⟩

theorem s484 : Excludes 12 6 26 0x575aab07796825574668785624022301 :=
  LayerReplay.replay validSix complete 0x575aab07796825574668785624022301 1 [(122,0xab9a,0x7b577b077a685925574668785624022301),(123,0x9a,0x7b577b077a685925574668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(22,16,17,true,[6]),(23,9,10,false,[]),(25,16,17,true,[9]),(26,16,17,true,[10]),(27,16,17,true,[11]),(52,5,6,false,[3]),(54,0,20,true,[6]),(55,9,10,false,[]),(57,0,10,true,[9]),(58,18,19,true,[10]),(59,18,19,true,[11]),(71,5,6,false,[4]),(73,5,6,false,[4]),(74,5,6,false,[4]),(75,5,6,false,[4]),(103,20,21,true,[7]),(105,9,10,false,[]),(106,21,10,false,[]),(107,0,0,true,[11]),(121,0,2,false,[]),(154,21,22,true,[10]),(155,0,2,true,[11]),(171,4,5,false,[])]
    (by decide +kernel) ⟨s253,s253,trivial⟩

theorem s485 : Excludes 12 6 26 0x55b45a6599a25574668785624022301 :=
  LayerReplay.replay validSix complete 0x55b45a6599a25574668785624022301 1 [(87,0xab9a7868,0x57455aab07796825574668785624022301),(89,0x0,0x59055b45a6599a25574668785624022301),(90,0x9a,0x59055b45a6599a25574668785624022301),(121,0x68564b37291508,0x319196b6ba86a440946486876542203210),(122,0x9a68564b37291508,0x319196b6ba86a440946486876542203210),(154,0x7a6b5a4b3a2a1808,0xb397b6a65194a1a9816486876514313210)] [] [(19,16,17,true,[3]),(21,9,11,false,[]),(23,16,17,true,[7]),(25,16,17,true,[9]),(26,16,17,true,[10]),(27,16,17,true,[11]),(53,9,11,false,[]),(55,18,19,true,[7]),(57,18,19,true,[9]),(58,18,19,true,[10]),(59,18,19,true,[11]),(91,0,0,false,[]),(123,21,27,true,[8,11]),(155,21,27,true,[8,11]),(171,21,27,true,[8,11])]
    (by decide +kernel) ⟨s260,s297,s297,MirrorLayer.mirror 0x1319696bab684a04494668785624022301 0x319196b6ba86a440946486876542203210 s245 (by decide +kernel),MirrorLayer.mirror 0x1319696bab684a04494668785624022301 0x319196b6ba86a440946486876542203210 s245 (by decide +kernel),MirrorLayer.mirror 0x3b796b6a15491a9a184668785641132301 0xb397b6a65194a1a9816486876514313210 s221 (by decide +kernel),trivial⟩

theorem s486 : Excludes 12 6 26 0x9a5b45a6599a25574668785624022301 :=
  LayerReplay.replay validSix complete 0x9a5b45a6599a25574668785624022301 0 [(5,0x7a6b5a4b3a2a1808,0xb397b6a65194a1a9816486876514313210),(138,0xab,0x5a8b9b45a6599a25574668785624022301)] [] [(19,16,17,true,[3]),(21,9,11,false,[1]),(23,16,17,true,[7]),(25,9,10,false,[1]),(26,16,17,true,[10]),(27,16,17,true,[11]),(53,9,11,false,[3]),(55,18,19,true,[7]),(57,9,10,false,[3]),(58,18,19,true,[10]),(59,18,19,true,[11]),(87,5,6,false,[5]),(89,0,9,false,[0,5]),(90,5,6,false,[]),(121,9,10,false,[7]),(122,20,25,true,[10]),(123,21,27,true,[8,11]),(155,9,10,false,[9]),(171,20,20,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x3b796b6a15491a9a184668785641132301 0xb397b6a65194a1a9816486876514313210 s221 (by decide +kernel),s268,trivial⟩

theorem s487 : Excludes 12 6 26 0x6b9b577aab6805594668785624022301 :=
  LayerReplay.replay validSix complete 0x6b9b577aab6805594668785624022301 1 [] [] [(18,0,2,false,[1]),(19,16,17,true,[3]),(20,5,6,false,[1]),(22,16,17,true,[6]),(23,5,7,false,[]),(25,10,11,false,[1]),(26,16,17,true,[10]),(35,0,0,false,[]),(36,0,2,false,[2]),(38,0,2,false,[2]),(39,0,2,false,[2]),(41,0,2,false,[2]),(42,0,2,false,[2]),(52,5,6,false,[3]),(54,0,20,true,[6]),(55,5,7,false,[]),(57,10,11,false,[3]),(58,18,19,true,[10]),(70,0,25,false,[]),(71,5,6,false,[4]),(73,5,6,false,[4]),(74,5,6,false,[4]),(103,0,20,false,[]),(105,20,21,false,[]),(106,23,25,true,[10]),(121,9,10,false,[7]),(122,0,5,false,[]),(154,7,25,false,[])]
    (by decide +kernel) trivial

theorem s488 : Excludes 12 6 26 0x27796b9bab6805594668785624022301 :=
  LayerReplay.replay validSix complete 0x27796b9bab6805594668785624022301 1 [] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,0,5,false,[1]),(22,16,17,true,[6]),(23,2,7,false,[]),(25,16,17,true,[9]),(26,10,11,false,[1]),(52,5,6,false,[3]),(53,0,5,false,[3]),(54,0,20,true,[6]),(55,0,7,false,[]),(57,18,19,true,[9]),(58,10,11,false,[3]),(69,0,5,false,[4]),(70,0,25,false,[]),(71,5,6,false,[4]),(73,5,6,false,[4]),(74,5,6,false,[4]),(86,0,20,false,[]),(87,0,5,false,[5]),(89,0,5,false,[5]),(90,0,5,false,[5]),(103,21,22,false,[]),(105,0,2,true,[9]),(106,20,21,false,[]),(121,0,2,false,[]),(122,10,11,false,[7]),(154,0,25,false,[])]
    (by decide +kernel) trivial

theorem s489 : Excludes 12 6 26 0x892667696bab05594668785624022301 :=
  LayerReplay.replay validSix complete 0x892667696bab05594668785624022301 1 [] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,0,5,false,[1]),(22,2,7,false,[]),(23,16,17,true,[7]),(24,16,17,true,[8]),(26,10,11,false,[1]),(52,5,6,false,[3]),(53,0,5,false,[3]),(54,0,7,false,[]),(55,18,19,true,[7]),(56,0,0,true,[8]),(58,10,11,false,[3]),(69,0,5,false,[4]),(70,5,6,false,[4]),(71,5,6,false,[4]),(72,0,25,false,[]),(74,5,6,false,[4]),(86,0,5,false,[5]),(87,0,5,false,[5]),(88,0,0,false,[]),(90,0,5,false,[5]),(103,0,2,false,[]),(104,0,2,false,[]),(106,10,11,false,[6]),(120,21,7,false,[]),(122,20,25,false,[]),(138,0,21,false,[])]
    (by decide +kernel) trivial

theorem s490 : Excludes 12 6 26 0x7867577a6bab05594668785624022301 :=
  LayerReplay.replay validSix complete 0x7867577a6bab05594668785624022301 1 [(121,0x0,0x797867577a6bab05594668785624022301),(122,0x9a,0x797867577a6bab05594668785624022301),(154,0xab,0x7867077b599b6a9a574668785624022301)] [] [(18,0,2,false,[1]),(19,16,17,true,[3]),(20,5,6,false,[1]),(22,5,7,false,[]),(23,16,17,true,[7]),(25,16,17,true,[9]),(26,16,17,true,[10]),(35,0,0,false,[]),(36,0,2,false,[2]),(38,0,0,false,[2]),(39,0,2,false,[2]),(41,0,2,false,[2]),(42,0,2,false,[2]),(52,5,6,false,[3]),(54,5,7,false,[]),(55,0,7,true,[7]),(57,18,19,true,[9]),(58,18,19,true,[10]),(70,5,6,false,[4]),(71,20,26,false,[]),(73,5,6,false,[4]),(74,5,6,false,[4]),(103,0,0,false,[]),(105,0,7,false,[]),(106,0,5,false,[])]
    (by decide +kernel) ⟨s308,s308,s306,trivial⟩

theorem s491 : Excludes 12 6 26 0x9a67577a6bab05594668785624022301 :=
  LayerReplay.replay validSix complete 0x9a67577a6bab05594668785624022301 1 [(120,0xab,0x7867077b599b6a9a574668785624022301)] [] [(18,0,2,false,[1]),(19,16,17,true,[3]),(20,5,6,false,[1]),(22,5,7,false,[]),(23,16,17,true,[7]),(25,7,10,false,[1]),(35,0,0,false,[]),(36,0,2,false,[2]),(38,0,0,false,[2]),(39,0,2,false,[2]),(41,0,2,false,[2]),(52,5,6,false,[3]),(54,5,7,false,[]),(55,0,7,true,[7]),(57,7,10,false,[3]),(70,5,6,false,[4]),(71,5,6,false,[4]),(73,5,6,false,[4]),(105,20,10,false,[6]),(121,20,7,false,[])]
    (by decide +kernel) ⟨s306,trivial⟩

theorem s492 : Excludes 12 6 26 0x19696bab04499a684668785624022301 :=
  LayerReplay.replay validSix complete 0x19696bab04499a684668785624022301 1 [] [] [(18,0,2,false,[1]),(19,16,17,true,[3]),(20,0,9,false,[1]),(21,5,6,false,[1]),(22,16,17,false,[]),(23,7,8,false,[1]),(26,9,10,false,[1]),(35,0,0,false,[]),(36,0,0,false,[2]),(37,0,2,false,[2]),(38,0,2,false,[2]),(39,0,2,false,[2]),(42,0,2,false,[2]),(52,0,9,false,[3]),(53,5,6,false,[3]),(54,18,19,true,[6]),(55,7,8,false,[3]),(58,9,10,false,[3]),(69,0,9,false,[4]),(70,0,0,false,[]),(71,0,9,false,[4]),(74,0,9,false,[4]),(86,5,6,false,[5]),(87,5,6,false,[5]),(90,5,6,false,[5]),(103,7,8,false,[6]),(106,9,10,false,[6]),(122,7,8,false,[7])]
    (by decide +kernel) trivial

theorem s493 : Excludes 12 6 26 0x6b099b4b24499a684668785624022301 :=
  LayerReplay.replay validSix complete 0x6b099b4b24499a684668785624022301 1 [(154,0x0,0x9a6b099b4b24499a684668785624022301)] [] [(19,16,17,true,[3]),(20,0,2,false,[1]),(21,5,6,false,[1]),(22,16,17,true,[6]),(23,7,8,false,[1]),(25,16,17,true,[9]),(26,16,17,true,[10]),(52,0,2,false,[3]),(53,5,6,false,[3]),(54,0,20,true,[6]),(55,7,8,false,[3]),(57,18,19,true,[9]),(58,18,19,true,[10]),(69,0,2,false,[4]),(70,0,2,false,[]),(71,0,2,false,[4]),(73,0,2,false,[]),(74,0,2,false,[]),(86,20,23,false,[]),(87,5,6,false,[5]),(89,5,6,false,[5]),(90,5,6,false,[5]),(103,20,21,false,[]),(105,0,9,false,[]),(106,0,20,true,[10]),(121,7,8,false,[7]),(122,7,8,false,[7])]
    (by decide +kernel) ⟨s311,trivial⟩

theorem s494 : Excludes 12 6 26 0x4549099b24499a684668785624022301 :=
  LayerReplay.replay validSix complete 0x4549099b24499a684668785624022301 1 [(90,0x0,0x5a4549099b24499a684668785624022301),(154,0x3913,0x1a25477aab077968574668785624022301)] [] [(19,16,17,true,[3]),(21,16,17,true,[5]),(22,16,17,true,[6]),(23,7,8,false,[1]),(25,16,17,true,[9]),(26,16,17,true,[10]),(27,16,17,true,[11]),(53,18,19,true,[5]),(54,0,20,true,[6]),(55,7,8,false,[3]),(57,18,19,true,[9]),(58,18,19,true,[10]),(59,0,20,true,[11]),(86,0,23,false,[]),(87,5,6,false,[5]),(89,5,6,false,[]),(91,4,27,true,[11]),(103,0,20,false,[]),(105,21,9,false,[]),(106,0,0,true,[10]),(107,9,11,false,[]),(121,7,8,false,[7]),(122,7,8,false,[7]),(123,7,8,false,[7]),(155,0,2,false,[]),(171,4,27,true,[11])]
    (by decide +kernel) ⟨s312,s270,trivial⟩

theorem s495 : Excludes 12 6 26 0x9a49099b24499a684668785624022301 :=
  LayerReplay.replay validSix complete 0x9a49099b24499a684668785624022301 1 [(69,0x3913,0x1a25477aab077968574668785624022301),(71,0x573913,0x1a25477aab077968574668785624022301),(106,0x0,0x6a9a49099b24499a684668785624022301)] [] [(19,16,17,true,[3]),(20,0,0,false,[1]),(21,5,6,false,[1]),(22,16,17,true,[6]),(23,7,8,false,[1]),(25,9,10,false,[1]),(27,16,17,true,[11]),(52,0,2,false,[3]),(53,5,6,false,[3]),(54,0,20,true,[6]),(55,7,8,false,[3]),(57,9,10,false,[3]),(59,0,20,true,[11]),(70,0,2,false,[]),(73,0,2,false,[]),(75,0,0,false,[]),(86,0,20,false,[]),(87,5,6,false,[5]),(89,4,9,false,[4,5]),(91,5,6,false,[5]),(103,0,20,false,[]),(105,21,9,false,[]),(107,9,11,false,[]),(121,4,9,false,[4,7]),(123,7,8,false,[7]),(155,0,2,false,[])]
    (by decide +kernel) ⟨s270,s270,s226,trivial⟩

theorem s496 : Excludes 12 6 26 0x1bab099b24499a684668785624022301 :=
  LayerReplay.replay validSix complete 0x1bab099b24499a684668785624022301 1 [] [] [(19,16,17,true,[3]),(20,4,27,false,[1]),(21,5,6,false,[1]),(22,16,17,true,[6]),(23,7,8,false,[1]),(25,16,27,true,[9]),(26,16,17,false,[]),(52,0,9,false,[]),(53,5,6,false,[3]),(54,0,20,true,[6]),(55,7,8,false,[3]),(57,9,11,false,[]),(58,9,10,false,[3]),(69,4,27,false,[4]),(70,0,2,false,[]),(71,4,27,false,[4]),(73,4,27,false,[4]),(74,0,2,false,[]),(86,16,17,false,[]),(87,5,6,false,[5]),(89,5,6,false,[5]),(90,5,6,false,[5]),(103,16,17,false,[]),(105,0,9,false,[]),(106,9,10,false,[6]),(121,7,8,false,[7]),(122,7,8,false,[7]),(154,0,25,false,[])]
    (by decide +kernel) trivial

theorem s497 : Excludes 12 6 26 0x96bab9b24499a684668785624022301 :=
  LayerReplay.replay validSix complete 0x96bab9b24499a684668785624022301 1 [] [] [(19,16,17,true,[3]),(20,2,9,false,[]),(21,5,6,false,[1]),(22,16,17,true,[6]),(23,7,8,false,[1]),(25,9,11,false,[]),(26,9,10,false,[1]),(52,0,9,false,[]),(53,5,6,false,[3]),(54,0,20,true,[6]),(55,7,8,false,[3]),(57,9,11,false,[]),(58,9,10,false,[3]),(69,4,27,false,[4]),(70,0,2,false,[]),(71,4,27,false,[4]),(73,4,27,false,[4]),(74,0,2,false,[]),(86,20,23,false,[]),(87,5,6,false,[5]),(89,5,6,false,[5]),(90,5,6,false,[5]),(103,20,21,false,[]),(105,0,9,false,[]),(106,20,21,false,[]),(121,7,8,false,[7]),(122,7,8,false,[7]),(154,0,25,false,[])]
    (by decide +kernel) trivial

theorem s498 : Excludes 12 6 26 0x6696bab24499a684668785624022301 :=
  ChargeStep.useChild 0x6696bab24499a684668785624022301 0x89549490b9426a94a96486876542203210 0x89694b37281506 25 (by decide +kernel) (MirrorLayer.mirror 0x984549099b24a6499a4668785624022301 0x89549490b9426a94a96486876542203210 s230 (by decide +kernel))

theorem s499 : Excludes 12 6 26 0x19696bab24499a684668785624022301 :=
  ChargeStep.useChild 0x19696bab24499a684668785624022301 0x89549490b9426a94a96486876542203210 0x89694b37281506 0 (by decide +kernel) (MirrorLayer.mirror 0x984549099b24a6499a4668785624022301 0x89549490b9426a94a96486876542203210 s230 (by decide +kernel))

theorem s500 : Excludes 12 6 26 0x1906696bab499a684668785624022301 :=
  LayerReplay.replay validSix complete 0x1906696bab499a684668785624022301 1 [(22,0x13,0x361906696bab499a684668785624022301),(36,0x89694b37281506,0x89549490b9426a94a96486876542203210)] [] [(18,0,2,false,[1]),(19,16,17,true,[3]),(21,5,6,false,[1,4]),(23,7,8,false,[1,4]),(26,9,10,false,[1,4]),(35,0,0,false,[]),(37,0,2,false,[2]),(38,0,2,false,[2]),(39,0,2,false,[2]),(42,0,2,false,[2]),(53,5,6,false,[3,4]),(54,18,19,true,[6]),(55,7,8,false,[3,4]),(58,9,10,false,[3,4]),(86,5,6,false,[4,5]),(87,5,6,false,[4,5]),(90,5,6,false,[4,5]),(103,7,8,false,[4,6]),(106,9,10,false,[4,6]),(122,7,8,false,[4,7])]
    (by decide +kernel) ⟨s272,MirrorLayer.mirror 0x984549099b24a6499a4668785624022301 0x89549490b9426a94a96486876542203210 s230 (by decide +kernel),trivial⟩

theorem s501 : Excludes 12 6 26 0x6a7a055725599a684668785624022301 :=
  LayerReplay.replay validSix complete 0x6a7a055725599a684668785624022301 1 [(107,0x0,0x6b6a7a055725599a684668785624022301),(155,0x0,0x9b6a7a055725599a684668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,0,2,false,[1]),(22,16,17,true,[6]),(23,9,10,false,[1]),(25,16,17,true,[9]),(27,16,17,true,[11]),(52,5,6,false,[3]),(53,0,2,false,[3]),(54,18,19,true,[6]),(55,9,10,false,[3]),(57,18,19,true,[9]),(59,18,19,true,[11]),(69,0,2,false,[4]),(70,0,25,false,[]),(71,4,7,false,[4]),(73,5,6,false,[4]),(75,5,6,false,[4]),(86,0,0,false,[]),(87,0,2,false,[]),(89,0,2,false,[]),(91,0,2,false,[5]),(103,20,21,false,[]),(105,21,25,true,[9]),(121,4,7,false,[]),(123,9,10,false,[7])]
    (by decide +kernel) ⟨s227,s313,trivial⟩

theorem s502 : Excludes 12 6 26 0x6b6a7a5725599a684668785624022301 :=
  LayerReplay.replay validSix complete 0x6b6a7a5725599a684668785624022301 0 [(5,0x0,0x6b6a7a055725599a684668785624022301),(6,0x0,0x66b6a7a5725599a684668785624022301),(27,0x0,0x1b6b6a7a5725599a684668785624022301),(59,0x13,0x1b6b6a7a5725599a684668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(22,9,11,false,[1]),(23,9,10,false,[1]),(25,16,17,true,[9]),(52,5,6,false,[3]),(54,9,11,false,[3]),(55,9,10,false,[3]),(57,18,19,true,[9]),(70,5,6,false,[4]),(71,4,7,false,[4,5]),(73,5,6,false,[4]),(75,0,5,false,[0]),(103,9,10,false,[6]),(105,9,11,false,[6]),(121,4,7,false,[5]),(123,0,9,false,[0]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s227,s228,s314,s314,trivial⟩

theorem s503 : Excludes 12 6 26 0x9b6a7a5725599a684668785624022301 :=
  LayerReplay.replay validSix complete 0x9b6a7a5725599a684668785624022301 0 [(5,0x0,0x9b6a7a055725599a684668785624022301),(9,0x0,0x99b6a7a5725599a684668785624022301),(89,0x0,0x599b6a7a5725599a684668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(22,16,17,true,[6]),(23,9,10,false,[1]),(25,5,9,false,[1]),(27,16,17,true,[11]),(52,5,6,false,[3]),(54,18,19,true,[6]),(55,9,10,false,[3]),(57,5,9,false,[3]),(59,18,19,true,[11]),(70,0,25,false,[0]),(71,4,7,false,[4,5]),(73,4,5,false,[4,5]),(75,5,6,false,[4]),(103,20,21,false,[]),(105,5,9,false,[6]),(107,20,21,true,[11]),(121,20,9,false,[7]),(123,4,7,false,[5])]
    (by decide +kernel) ⟨s313,s315,s316,trivial⟩

theorem s504 : Excludes 12 6 26 0x99b7a5725599a684668785624022301 :=
  LayerReplay.replay validSix complete 0x99b7a5725599a684668785624022301 1 [(89,0xab9b,0x79577b077a685925574668785624022301),(106,0x0,0x99b6a7a5725599a684668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(22,16,17,true,[6]),(23,9,10,false,[1]),(25,5,9,false,[]),(27,16,17,true,[11]),(52,5,6,false,[3]),(54,0,20,true,[6]),(55,9,10,false,[3]),(57,5,9,false,[]),(59,18,19,true,[11]),(71,4,7,false,[4,5]),(73,5,6,false,[4]),(75,5,6,false,[4]),(103,21,9,false,[]),(105,23,9,false,[]),(107,9,11,false,[]),(121,9,10,false,[7]),(123,4,7,false,[5]),(155,0,0,false,[])]
    (by decide +kernel) ⟨s252,s315,trivial⟩

theorem s505 : Excludes 12 6 26 0xab07795b25599a684668785624022301 :=
  LayerReplay.replay validSix complete 0xab07795b25599a684668785624022301 1 [(107,0x0,0x6bab07795b25599a684668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,2,5,false,[]),(22,16,17,true,[6]),(23,0,7,false,[1]),(25,16,17,true,[9]),(26,9,10,false,[1]),(52,5,6,false,[3]),(53,0,5,false,[]),(54,0,20,true,[6]),(55,0,7,false,[3]),(57,18,19,true,[9]),(58,9,10,false,[3]),(69,0,2,false,[4]),(71,0,7,false,[4]),(73,5,6,false,[4]),(74,5,6,false,[4]),(86,0,23,false,[]),(87,0,0,false,[5]),(89,0,2,false,[]),(90,0,2,false,[]),(103,0,20,false,[]),(105,20,9,false,[]),(106,9,10,false,[6]),(121,0,0,false,[]),(122,0,7,false,[7]),(154,9,10,false,[9])]
    (by decide +kernel) ⟨s317,trivial⟩

theorem s506 : Excludes 12 6 26 0x6b099b5b25599a684668785624022301 :=
  LayerReplay.replay validSix complete 0x6b099b5b25599a684668785624022301 1 [(121,0x5747,0x5968244a1b9bab04494668785624022301),(122,0x57,0x6b099b7b27799a68594668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,2,5,false,[]),(22,16,17,true,[6]),(23,16,17,true,[7]),(25,5,9,false,[]),(26,16,17,true,[10]),(52,5,6,false,[3]),(53,0,5,false,[]),(54,18,19,true,[6]),(55,18,19,true,[7]),(57,5,9,false,[]),(58,18,19,true,[10]),(69,0,2,false,[4]),(70,0,27,false,[]),(71,20,21,false,[]),(73,5,6,false,[4]),(74,5,6,false,[4]),(86,0,23,false,[]),(87,0,2,false,[5]),(89,0,2,false,[]),(90,0,2,false,[]),(103,20,27,false,[]),(105,20,21,false,[]),(106,0,27,true,[10]),(154,0,5,false,[])]
    (by decide +kernel) ⟨s249,s309,trivial⟩

theorem s507 : Excludes 12 6 26 0x6bab077925599a684668785624022301 :=
  LayerReplay.replay validSix complete 0x6bab077925599a684668785624022301 1 [] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,2,5,false,[]),(22,16,17,true,[6]),(23,0,7,false,[1]),(25,16,17,true,[9]),(26,9,10,false,[1]),(52,5,6,false,[3]),(53,0,5,false,[]),(54,18,19,true,[6]),(55,0,7,false,[3]),(57,18,19,true,[9]),(58,9,10,false,[3]),(69,5,6,false,[4]),(70,0,25,false,[]),(71,0,7,false,[4]),(73,5,6,false,[4]),(74,5,6,false,[4]),(86,23,25,false,[]),(87,0,20,false,[5]),(89,0,2,false,[]),(90,9,10,false,[5]),(103,0,7,false,[6]),(105,0,2,true,[9]),(106,20,21,false,[]),(121,0,0,false,[]),(122,0,7,false,[7]),(154,9,10,false,[9])]
    (by decide +kernel) trivial

theorem s508 : Excludes 12 6 26 0x4559099b25599a684668785624022301 :=
  LayerReplay.replay validSix complete 0x4559099b25599a684668785624022301 1 [(90,0x0,0x5a4559099b25599a684668785624022301),(121,0x0,0x794559099b25599a684668785624022301),(122,0x57,0x4779099b27799a68594668785624022301),(154,0x3913,0x1a25477aab077968574668785624022301)] [] [(19,16,17,true,[3]),(21,16,17,true,[5]),(22,16,17,true,[6]),(23,16,17,true,[7]),(25,16,17,true,[9]),(26,16,17,true,[10]),(27,16,17,true,[11]),(53,18,19,true,[5]),(54,0,20,true,[6]),(55,18,19,true,[7]),(57,18,19,true,[9]),(58,18,19,true,[10]),(59,18,19,true,[11]),(86,0,23,false,[]),(87,5,6,false,[5]),(89,5,6,false,[]),(91,21,22,true,[11]),(103,0,20,false,[]),(105,23,9,false,[]),(106,0,0,true,[10]),(107,9,11,false,[]),(123,21,22,true,[11]),(155,0,2,false,[]),(171,21,22,true,[11])]
    (by decide +kernel) ⟨s318,s319,s310,s270,trivial⟩

theorem s509 : Excludes 12 6 26 0x9a59099b25599a684668785624022301 :=
  LayerReplay.replay validSix complete 0x9a59099b25599a684668785624022301 1 [(69,0x3913,0x1a25477aab077968574668785624022301),(87,0xab9b7b,0x79577b077a685925574668785624022301),(106,0x0,0x6a9a59099b25599a684668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,0,20,false,[1]),(22,16,17,true,[6]),(23,16,17,true,[7]),(25,9,10,false,[1]),(27,16,17,true,[11]),(52,5,6,false,[3]),(53,0,5,false,[]),(54,0,20,true,[6]),(55,18,19,true,[7]),(57,9,10,false,[3]),(59,18,19,true,[11]),(71,5,6,false,[4]),(73,4,5,false,[4,5]),(75,5,6,false,[4]),(86,0,5,false,[5]),(89,0,2,false,[]),(91,0,0,false,[]),(103,0,20,false,[]),(105,23,9,false,[]),(107,9,11,false,[]),(121,9,10,false,[7]),(123,21,22,true,[11]),(155,0,2,false,[])]
    (by decide +kernel) ⟨s270,s252,s229,trivial⟩

theorem s510 : Excludes 12 6 26 0x8b099b4b24a6499a4668785624022301 :=
  LayerReplay.replay validSix complete 0x8b099b4b24a6499a4668785624022301 1 [(154,0x0,0x9a8b099b4b24a6499a4668785624022301)] [] [(19,16,17,true,[3]),(20,0,2,false,[1]),(21,5,6,false,[1]),(23,7,8,false,[1]),(24,16,17,true,[8]),(25,16,17,true,[9]),(26,16,17,true,[10]),(52,0,2,false,[3]),(53,5,6,false,[3]),(55,7,8,false,[3]),(56,0,20,true,[8]),(57,18,19,true,[9]),(58,18,19,true,[10]),(69,0,2,false,[4]),(71,0,2,false,[4]),(72,0,2,false,[]),(73,0,2,false,[]),(74,0,2,false,[]),(87,5,6,false,[5]),(88,0,27,false,[]),(89,5,6,false,[5]),(90,5,6,false,[5]),(120,0,27,false,[]),(121,7,8,false,[7]),(122,7,8,false,[7]),(137,0,21,false,[]),(138,0,20,true,[10])]
    (by decide +kernel) ⟨s320,trivial⟩

theorem s511 : Excludes 12 6 26 0x8949099b24a6499a4668785624022301 :=
  ChargeStep.useChild 0x8949099b24a6499a4668785624022301 0x984549099b24a6499a4668785624022301 0x89 4 (by decide +kernel) (s230)

theorem s512 : Excludes 12 6 26 0x9a49099b24a6499a4668785624022301 :=
  LayerReplay.replay validSix complete 0x9a49099b24a6499a4668785624022301 1 [(69,0xab9b7b685b45,0x79577b077a685925574668785624022301),(71,0xab9b7b6845,0x79577b077a685925574668785624022301),(138,0x0,0x8a9a49099b24a6499a4668785624022301)] [] [(19,16,17,true,[3]),(20,0,0,false,[1]),(21,5,6,false,[1]),(23,7,8,false,[1]),(25,9,10,false,[1]),(26,16,17,true,[10]),(27,16,17,true,[11]),(52,0,2,false,[3]),(53,5,6,false,[3]),(55,7,8,false,[3]),(57,9,10,false,[3]),(58,18,19,true,[10]),(59,0,20,true,[11]),(73,0,2,false,[]),(75,0,0,false,[]),(87,5,6,false,[5]),(89,4,9,false,[4,5]),(90,5,6,false,[5]),(91,5,6,false,[5]),(121,4,9,false,[4,7]),(122,7,8,false,[7]),(123,7,8,false,[7]),(155,0,2,false,[]),(171,16,17,true,[1,11])]
    (by decide +kernel) ⟨s252,s252,s231,trivial⟩

theorem s513 : Excludes 12 6 26 0x8a9a099b24a6499a4668785624022301 :=
  LayerReplay.replay validSix complete 0x8a9a099b24a6499a4668785624022301 1 [(139,0x0,0x8b8a9a099b24a6499a4668785624022301)] [] [(19,16,17,true,[3]),(20,2,9,false,[]),(21,5,6,false,[1]),(23,7,8,false,[1]),(24,16,17,true,[8]),(25,0,11,false,[1]),(27,16,17,true,[11]),(52,0,9,false,[]),(53,5,6,false,[3]),(55,7,8,false,[3]),(56,18,19,true,[8]),(57,0,11,false,[3]),(59,0,20,true,[11]),(69,5,6,false,[4]),(71,7,8,false,[4]),(72,0,2,false,[]),(73,0,9,false,[4]),(75,0,2,false,[]),(87,5,6,false,[5]),(88,20,25,false,[]),(89,0,11,false,[5]),(91,20,23,false,[]),(120,20,25,false,[]),(121,0,11,false,[7]),(123,20,21,false,[]),(137,0,21,false,[]),(155,0,0,false,[])]
    (by decide +kernel) ⟨s232,trivial⟩

theorem s514 : Excludes 12 6 26 0x98bab9b24a6499a4668785624022301 :=
  LayerReplay.replay validSix complete 0x98bab9b24a6499a4668785624022301 1 [] [] [(19,16,17,true,[3]),(20,2,9,false,[]),(21,5,6,false,[1]),(23,7,8,false,[1]),(24,16,17,true,[8]),(25,9,11,false,[]),(26,9,10,false,[1]),(52,0,9,false,[]),(53,5,6,false,[3]),(55,7,8,false,[3]),(56,0,0,true,[8]),(57,9,11,false,[]),(58,9,10,false,[3]),(69,4,27,false,[4]),(71,4,27,false,[4]),(72,0,2,false,[]),(73,4,27,false,[4]),(74,0,2,false,[]),(87,5,6,false,[5]),(88,0,25,false,[]),(89,5,6,false,[5]),(90,5,6,false,[5]),(120,0,25,false,[]),(121,7,8,false,[7]),(122,7,8,false,[7]),(137,0,21,false,[]),(138,0,21,false,[]),(154,9,10,false,[9])]
    (by decide +kernel) trivial

theorem s515 : Excludes 12 6 26 0x8898bab24a6499a4668785624022301 :=
  ChargeStep.useChild 0x8898bab24a6499a4668785624022301 0x89549490b9426a94a96486876542203210 0x894b37281506 25 (by decide +kernel) (MirrorLayer.mirror 0x984549099b24a6499a4668785624022301 0x89549490b9426a94a96486876542203210 s230 (by decide +kernel))

theorem s516 : Excludes 12 6 26 0x8b8a9a099ba6499a4668785624022301 :=
  ChargeStep.useChild 0x8b8a9a099ba6499a4668785624022301 0x1b8b8a9a099ba6499a4668785624022301 0x0 27 (by decide +kernel) (s321)

theorem s517 : Excludes 12 6 26 0x1bab7b277905599a4668785624022301 :=
  LayerReplay.replay validSix complete 0x1bab7b277905599a4668785624022301 1 [(104,0x796b5b463b2b08,0xb3b710a1ba547591816486876514313210),(105,0x9b8b79675b463b2b08,0x74b3b710a1ba7591816486876514313210)] [] [(19,16,17,true,[3,6]),(20,5,6,false,[1]),(21,0,5,false,[1]),(23,2,7,false,[]),(25,21,22,true,[8,9]),(26,16,17,true,[6]),(52,5,6,false,[3]),(53,0,5,false,[3]),(55,0,7,false,[]),(57,18,19,true,[6,9]),(58,18,19,true,[6,10]),(69,0,5,false,[4]),(71,0,25,false,[4]),(73,5,6,false,[4]),(74,5,6,false,[4]),(87,0,0,false,[5]),(89,0,0,false,[]),(90,0,5,false,[5]),(121,0,2,false,[]),(122,0,25,false,[]),(154,21,22,true,[8,10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x3b7b011aab455719184668785641132301 0xb3b710a1ba547591816486876514313210 s171 (by decide +kernel),MirrorLayer.mirror 0x473b7b011aab5719184668785641132301 0x74b3b710a1ba7591816486876514313210 s182 (by decide +kernel),trivial⟩

theorem s518 : Excludes 12 6 26 0x6bab7b277905599a4668785624022301 :=
  LayerReplay.replay validSix complete 0x6bab7b277905599a4668785624022301 1 [(104,0x796b5b463b2b1808,0xb3b751a1ba547591816486876514313210)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,0,5,false,[1]),(22,16,17,true,[6]),(23,2,7,false,[]),(25,16,17,true,[9]),(26,9,10,false,[1]),(52,5,6,false,[3]),(53,0,5,false,[3]),(54,16,17,true,[1,6]),(55,0,7,false,[]),(57,18,19,true,[9]),(58,9,10,false,[3]),(69,0,5,false,[4]),(70,0,25,false,[]),(71,0,25,false,[4]),(73,5,6,false,[4]),(74,5,6,false,[4]),(86,0,20,false,[]),(87,0,0,false,[5]),(89,0,0,false,[]),(90,0,5,false,[5]),(103,0,20,false,[]),(105,0,0,true,[9]),(106,0,20,false,[]),(121,0,2,false,[]),(122,0,25,false,[]),(154,9,10,false,[9])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x3b7b151aab455719184668785641132301 0xb3b751a1ba547591816486876514313210 s173 (by decide +kernel),trivial⟩

theorem s519 : Excludes 12 6 26 0x8bab7b277905599a4668785624022301 :=
  LayerReplay.replay validSix complete 0x8bab7b277905599a4668785624022301 1 [(104,0x796b5b463b2b1808,0xb3b751a1ba547591816486876514313210),(105,0x9b8b79675b463b2b1808,0x74b3b751a1ba7591816486876514313210)] [] [(19,16,17,true,[3,6]),(20,5,6,false,[1]),(21,0,5,false,[1]),(23,2,7,false,[]),(24,16,17,true,[6,8]),(25,16,17,true,[6,9]),(26,16,17,true,[6,10]),(52,5,6,false,[3]),(53,0,5,false,[3]),(55,0,7,false,[]),(56,0,0,true,[8]),(57,18,19,true,[6,9]),(58,18,19,true,[6,10]),(69,0,5,false,[4]),(71,0,25,false,[4]),(72,0,25,false,[]),(73,5,6,false,[4]),(74,5,6,false,[4]),(87,0,0,false,[5]),(88,0,0,false,[]),(89,0,0,false,[]),(90,0,5,false,[5]),(120,0,2,false,[]),(121,0,2,false,[]),(122,0,25,false,[]),(137,9,27,false,[]),(138,0,21,false,[]),(154,21,22,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x3b7b151aab455719184668785641132301 0xb3b751a1ba547591816486876514313210 s173 (by decide +kernel),MirrorLayer.mirror 0x473b7b151aab5719184668785641132301 0x74b3b751a1ba7591816486876514313210 s184 (by decide +kernel),trivial⟩

theorem s520 : Excludes 12 6 26 0x4559099ba625599a4668785624022301 :=
  ChargeStep.useChild 0x4559099ba625599a4668785624022301 0x984559099ba625599a4668785624022301 0x0 24 (by decide +kernel) (s233)

theorem s521 : Excludes 12 6 26 0x8959099ba625599a4668785624022301 :=
  ChargeStep.useChild 0x8959099ba625599a4668785624022301 0x984559099ba625599a4668785624022301 0x8945 5 (by decide +kernel) (s233)

theorem s522 : Excludes 12 6 26 0x8a9a099ba625599a4668785624022301 :=
  LayerReplay.replay validSix complete 0x8a9a099ba625599a4668785624022301 1 [(87,0x5747,0x458a9a099ba625599a4668785624022301),(88,0x45,0x488a9a099b24a6499a4668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,2,5,false,[]),(23,16,17,true,[7]),(24,16,17,true,[8]),(25,0,11,false,[1]),(27,16,17,true,[11]),(52,5,6,false,[3]),(53,0,5,false,[]),(55,18,19,true,[7]),(56,18,19,true,[8]),(57,0,11,false,[3]),(59,18,19,true,[11]),(69,5,6,false,[4]),(71,20,21,false,[]),(72,20,25,false,[]),(73,0,11,false,[4]),(75,5,6,false,[4]),(89,0,9,false,[5]),(91,0,2,false,[]),(120,20,25,false,[]),(121,0,11,false,[7]),(123,21,22,true,[11]),(137,0,21,false,[]),(139,21,22,true,[11]),(155,0,0,false,[])]
    (by decide +kernel) ⟨s275,s273,trivial⟩

theorem s523 : Excludes 12 6 26 0xab5b25690779599a4668785624022301 :=
  LayerReplay.replay validSix complete 0xab5b25690779599a4668785624022301 1 [(139,0x0,0x8bab5b25690779599a4668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,2,5,false,[]),(22,16,17,true,[6]),(23,0,7,false,[1]),(26,9,10,false,[1]),(52,5,6,false,[3]),(53,0,5,false,[]),(54,18,19,true,[6]),(55,0,7,false,[3]),(58,9,10,false,[3]),(69,0,2,false,[4]),(70,5,6,false,[4]),(71,0,7,false,[4]),(74,5,6,false,[4]),(86,4,5,false,[5]),(87,0,0,false,[5]),(90,0,2,false,[]),(103,0,20,false,[]),(106,9,10,false,[6]),(122,0,7,false,[7])]
    (by decide +kernel) ⟨s234,trivial⟩

theorem s524 : Excludes 12 6 26 0x8bab25690779599a4668785624022301 :=
  LayerReplay.replay validSix complete 0x8bab25690779599a4668785624022301 1 [(86,0x8969574a,0x7927796b9bab6805594668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,2,5,false,[]),(22,16,17,true,[6]),(23,0,7,false,[1]),(24,16,17,true,[8]),(26,9,10,false,[1]),(52,5,6,false,[3]),(53,0,5,false,[]),(54,18,19,true,[6]),(55,0,7,false,[3]),(56,0,5,true,[8]),(58,9,10,false,[3]),(69,5,6,false,[4]),(70,5,6,false,[4]),(71,0,7,false,[4]),(72,0,25,false,[]),(74,5,6,false,[4]),(87,0,20,false,[5]),(88,0,2,false,[]),(90,9,10,false,[5]),(103,0,20,false,[]),(104,0,2,true,[8]),(106,9,10,false,[6]),(120,0,5,false,[]),(122,0,7,false,[7]),(138,0,21,false,[])]
    (by decide +kernel) ⟨s271,trivial⟩

theorem s525 : Excludes 12 6 26 0x6a066b256979599a4668785624022301 :=
  LayerReplay.replay validSix complete 0x6a066b256979599a4668785624022301 1 [(138,0x0,0x8a6a066b256979599a4668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,2,5,false,[]),(22,0,11,false,[1]),(27,16,17,true,[11]),(52,5,6,false,[3]),(53,0,5,false,[]),(54,0,11,false,[3]),(59,0,0,true,[11]),(69,5,6,false,[4]),(70,0,11,false,[4]),(75,5,6,false,[4]),(86,0,9,false,[5]),(91,21,22,true,[8,11]),(107,0,0,false,[])]
    (by decide +kernel) ⟨s235,trivial⟩

theorem s526 : Excludes 12 6 26 0x8a6a066b6979599a4668785624022301 :=
  LayerReplay.replay validSix complete 0x8a6a066b6979599a4668785624022301 1 [(37,0x0,0x8a6a066b256979599a4668785624022301),(39,0xab9b8a78695a463b2b1808,0x5393b3b774a7a975816486876514313210)] [] [(18,0,2,false,[1]),(19,16,17,true,[3]),(20,5,6,false,[1,5]),(22,0,11,false,[1]),(24,16,17,true,[8]),(27,16,17,true,[11]),(35,0,0,false,[]),(36,0,2,false,[2]),(38,0,2,false,[2]),(40,0,2,false,[2]),(43,0,2,false,[2]),(52,5,6,false,[3,5]),(54,0,11,false,[3]),(56,0,25,true,[8]),(59,0,0,true,[11]),(70,0,11,false,[4]),(72,0,25,false,[]),(75,5,6,false,[4,5]),(104,0,21,false,[]),(107,0,0,false,[]),(139,0,25,true,[11])]
    (by decide +kernel) ⟨s235,MirrorLayer.mirror 0x35393b7b477a9a57184668785641132301 0x5393b3b774a7a975816486876514313210 s220 (by decide +kernel),trivial⟩

theorem s527 : Excludes 12 6 26 0x679b1aab455a19184668785641132301 :=
  early validSix 0x679b1aab455a19184668785641132301 0x9b1aab455a19184668785641132301 0 (103,4,21,false,[]) (by decide +kernel)

theorem s528 : Excludes 12 6 26 0x174b343a397957184668785641132301 :=
  early validSix 0x174b343a397957184668785641132301 0x4b343a397957184668785641132301 0 (23,16,18,false,[]) (by decide +kernel)

theorem s529 : Excludes 12 6 26 0x364619696bab04494668785624022301 :=
  early validSix 0x364619696bab04494668785624022301 0x4619696bab04494668785624022301 0 (54,18,19,true,[6]) (by decide +kernel)

theorem s530 : Excludes 12 6 26 0x9b599b676a9a05574668785624022301 :=
  early validSix 0x9b599b676a9a05574668785624022301 0x599b676a9a05574668785624022301 0 (155,0,5,false,[]) (by decide +kernel)

theorem s531 : Excludes 12 6 26 0x5b7a0779685925574668785624022301 :=
  early validSix 0x5b7a0779685925574668785624022301 0x7a0779685925574668785624022301 0 (91,4,5,false,[5]) (by decide +kernel)

theorem s532 : Excludes 12 6 26 0x4b7a0779685925574668785624022301 :=
  early validSix 0x4b7a0779685925574668785624022301 0x7a0779685925574668785624022301 0 (75,5,6,false,[4]) (by decide +kernel)

theorem s533 : Excludes 12 6 26 0x57ab0779685925574668785624022301 :=
  early validSix 0x57ab0779685925574668785624022301 0xab0779685925574668785624022301 0 (87,0,2,false,[]) (by decide +kernel)

theorem s534 : Excludes 12 6 26 0x5b79077a685925574668785624022301 :=
  early validSix 0x5b79077a685925574668785624022301 0x79077a685925574668785624022301 0 (91,4,5,false,[5]) (by decide +kernel)

theorem s535 : Excludes 12 6 26 0xab79077a685925574668785624022301 :=
  early validSix 0xab79077a685925574668785624022301 0x79077a685925574668785624022301 0 (171,21,22,true,[11]) (by decide +kernel)

theorem s536 : Excludes 12 6 26 0x7b79077a685925574668785624022301 :=
  early validSix 0x7b79077a685925574668785624022301 0x79077a685925574668785624022301 0 (123,0,10,false,[7]) (by decide +kernel)

theorem s537 : Excludes 12 6 26 0x497b077a685925574668785624022301 :=
  early validSix 0x497b077a685925574668785624022301 0x7b077a685925574668785624022301 0 (73,5,6,false,[4]) (by decide +kernel)

theorem s538 : Excludes 12 6 26 0x4b6a7a07795925574668785624022301 :=
  early validSix 0x4b6a7a07795925574668785624022301 0x6a7a07795925574668785624022301 0 (75,5,6,false,[4]) (by decide +kernel)

theorem s539 : Excludes 12 6 26 0x496b6a077a5925574668785624022301 :=
  early validSix 0x496b6a077a5925574668785624022301 0x6b6a077a5925574668785624022301 0 (73,5,6,false,[4]) (by decide +kernel)

theorem s540 : Excludes 12 6 26 0x7b796a077a5925574668785624022301 :=
  early validSix 0x7b796a077a5925574668785624022301 0x796a077a5925574668785624022301 0 (123,0,10,false,[7]) (by decide +kernel)

theorem s541 : Excludes 12 6 26 0x5b796a077a5925574668785624022301 :=
  early validSix 0x5b796a077a5925574668785624022301 0x796a077a5925574668785624022301 0 (91,4,5,false,[5]) (by decide +kernel)

theorem s542 : Excludes 12 6 26 0x7b6979077a5925574668785624022301 :=
  early validSix 0x7b6979077a5925574668785624022301 0x6979077a5925574668785624022301 0 (123,0,10,false,[7]) (by decide +kernel)

theorem s543 : Excludes 12 6 26 0x5b6979077a5925574668785624022301 :=
  early validSix 0x5b6979077a5925574668785624022301 0x6979077a5925574668785624022301 0 (91,4,5,false,[5]) (by decide +kernel)

theorem s544 : Excludes 12 6 26 0xab6979077a5925574668785624022301 :=
  early validSix 0xab6979077a5925574668785624022301 0x6979077a5925574668785624022301 0 (171,21,22,true,[8,11]) (by decide +kernel)

theorem s545 : Excludes 12 6 26 0x7b8979077a5925574668785624022301 :=
  early validSix 0x7b8979077a5925574668785624022301 0x8979077a5925574668785624022301 0 (123,0,10,false,[7]) (by decide +kernel)

theorem s546 : Excludes 12 6 26 0x5b8979077a5925574668785624022301 :=
  early validSix 0x5b8979077a5925574668785624022301 0x8979077a5925574668785624022301 0 (91,4,5,false,[5]) (by decide +kernel)

theorem s547 : Excludes 12 6 26 0x9b7a5707796825574668785624022301 :=
  early validSix 0x9b7a5707796825574668785624022301 0x7a5707796825574668785624022301 0 (155,21,22,true,[11]) (by decide +kernel)

theorem s548 : Excludes 12 6 26 0x797a5707796825574668785624022301 :=
  early validSix 0x797a5707796825574668785624022301 0x7a5707796825574668785624022301 0 (121,0,2,false,[]) (by decide +kernel)

theorem s549 : Excludes 12 6 26 0x9bab5707796825574668785624022301 :=
  early validSix 0x9bab5707796825574668785624022301 0xab5707796825574668785624022301 0 (155,0,2,true,[11]) (by decide +kernel)

theorem s550 : Excludes 12 6 26 0x9aab5707796825574668785624022301 :=
  early validSix 0x9aab5707796825574668785624022301 0xab5707796825574668785624022301 0 (154,21,22,true,[10]) (by decide +kernel)

theorem s551 : Excludes 12 6 26 0x59ab7a07796825574668785624022301 :=
  early validSix 0x59ab7a07796825574668785624022301 0xab7a07796825574668785624022301 0 (89,0,2,false,[]) (by decide +kernel)

theorem s552 : Excludes 12 6 26 0x5a9b45599a6825574668785624022301 :=
  early validSix 0x5a9b45599a6825574668785624022301 0x9b45599a6825574668785624022301 0 (90,5,6,false,[]) (by decide +kernel)

theorem s553 : Excludes 12 6 26 0x676bab599a6825574668785624022301 :=
  early validSix 0x676bab599a6825574668785624022301 0x6bab599a6825574668785624022301 0 (103,20,25,false,[]) (by decide +kernel)

theorem s554 : Excludes 12 6 26 0x696b6a7a077925574668785624022301 :=
  early validSix 0x696b6a7a077925574668785624022301 0x6b6a7a077925574668785624022301 0 (105,21,22,true,[8,9]) (by decide +kernel)

theorem s555 : Excludes 12 6 26 0x9a576bab077925574668785624022301 :=
  early validSix 0x9a576bab077925574668785624022301 0x576bab077925574668785624022301 0 (154,21,22,true,[8,10]) (by decide +kernel)

theorem s556 : Excludes 12 6 26 0x5907796b6a9a25574668785624022301 :=
  early validSix 0x5907796b6a9a25574668785624022301 0x7796b6a9a25574668785624022301 0 (89,0,2,false,[]) (by decide +kernel)

theorem s557 : Excludes 12 6 26 0x6b6a45597a9a25574668785624022301 :=
  early validSix 0x6b6a45597a9a25574668785624022301 0x6a45597a9a25574668785624022301 0 (107,20,25,true,[11]) (by decide +kernel)

theorem s558 : Excludes 12 6 26 0x698b6b6a7a0779574668785624022301 :=
  early validSix 0x698b6b6a7a0779574668785624022301 0x8b6b6a7a0779574668785624022301 0 (105,21,22,true,[9]) (by decide +kernel)

theorem s559 : Excludes 12 6 26 0x7927799bab6805594668785624022301 :=
  early validSix 0x7927799bab6805594668785624022301 0x27799bab6805594668785624022301 0 (121,0,2,false,[]) (by decide +kernel)

theorem s560 : Excludes 12 6 26 0x7927796b9bab68594668785624022301 :=
  early validSix 0x7927796b9bab68594668785624022301 0x27796b9bab68594668785624022301 0 (121,0,2,false,[0]) (by decide +kernel)

theorem s561 : Excludes 12 6 26 0x9a8bab4b24a6499a4668785624022301 :=
  early validSix 0x9a8bab4b24a6499a4668785624022301 0x8bab4b24a6499a4668785624022301 0 (154,9,10,false,[9]) (by decide +kernel)

theorem s562 : Excludes 12 6 26 0x5b49099b24a6499a4668785624022301 :=
  early validSix 0x5b49099b24a6499a4668785624022301 0x49099b24a6499a4668785624022301 0 (91,5,6,false,[5]) (by decide +kernel)

theorem s563 : Excludes 12 6 26 0x5a9b077aa625599a4668785624022301 :=
  early validSix 0x5a9b077aa625599a4668785624022301 0x9b077aa625599a4668785624022301 0 (90,20,25,true,[10]) (by decide +kernel)

theorem s564 : Excludes 12 6 26 0x4959099ba625599a4668785624022301 :=
  early validSix 0x4959099ba625599a4668785624022301 0x59099ba625599a4668785624022301 0 (73,5,6,false,[4]) (by decide +kernel)

theorem s565 : Excludes 12 6 26 0x6b575b256979599a4668785624022301 :=
  early validSix 0x6b575b256979599a4668785624022301 0x575b256979599a4668785624022301 0 (107,21,22,true,[8,11]) (by decide +kernel)

theorem s566 : Excludes 12 6 26 0x477aab15571a19184668785641132301 :=
  Frontier.carry false 0x69151b491a9a57184668785641132301 0 0xab9b67 0x477aab15571a19184668785641132301 (early validSix 0x69151b491a9a57184668785641132301 0x151b491a9a57184668785641132301 0 (105,21,23,true,[9]) (by decide +kernel)) (by decide +kernel)

theorem s567 : Excludes 12 6 26 0xab343a37175719184668785641132301 :=
  Frontier.carry false 0x1b3b39799a4557184668785641132301 0 0x9a89786a573415 0xab343a37175719184668785641132301 (early validSix 0x1b3b39799a4557184668785641132301 0x3b39799a4557184668785641132301 0 (27,16,4,true,[11]) (by decide +kernel)) (by decide +kernel)

theorem s568 : Excludes 12 6 26 0x4aab3a37175719184668785641132301 :=
  Frontier.carry false 0x1b3b39799a4557184668785641132301 0 0x9a89786a5715 0x4aab3a37175719184668785641132301 (early validSix 0x1b3b39799a4557184668785641132301 0x3b39799a4557184668785641132301 0 (27,16,4,true,[11]) (by decide +kernel)) (by decide +kernel)

theorem s569 : Excludes 12 6 26 0x9b6a4b24499a04494668785624022301 :=
  Frontier.carry false 0x179a577a4aab59184668785641132301 0 0xab8b57473b251704 0x9b6a4b24499a04494668785624022301 (early validSix 0x179a577a4aab59184668785641132301 0x9a577a4aab59184668785641132301 0 (23,5,7,false,[1]) (by decide +kernel)) (by decide +kernel)

theorem s570 : Excludes 12 6 26 0x7b7a0779685925574668785624022301 :=
  Frontier.carry false 0x577b077a9a6825574668785624022301 0 0xab9a7959 0x7b7a0779685925574668785624022301 (early validSix 0x577b077a9a6825574668785624022301 0x7b077a9a6825574668785624022301 0 (87,0,20,false,[5]) (by decide +kernel)) (by decide +kernel)

theorem s571 : Excludes 12 6 26 0x696b6a9a685925574668785624022301 :=
  Frontier.carry false 0x496b6a9a685925574668785624022301 0 0x46 0x696b6a9a685925574668785624022301 (early validSix 0x496b6a9a685925574668785624022301 0x6b6a9a685925574668785624022301 0 (73,5,6,false,[4]) (by decide +kernel)) (by decide +kernel)

theorem s572 : Excludes 12 6 26 0x7b9b6a9a685925574668785624022301 :=
  Frontier.carry false 0x4a8b9ba6599a25574668785624022301 0 0xab685947 0x7b9b6a9a685925574668785624022301 (early validSix 0x4a8b9ba6599a25574668785624022301 0x8b9ba6599a25574668785624022301 0 (74,5,6,false,[4]) (by decide +kernel)) (by decide +kernel)

theorem s573 : Excludes 12 6 26 0x7b099b9a685925574668785624022301 :=
  Frontier.carry false 0x4a9b05a6599a25574668785624022301 0 0xab685947 0x7b099b9a685925574668785624022301 (early validSix 0x4a9b05a6599a25574668785624022301 0x9b05a6599a25574668785624022301 0 (74,5,6,false,[4]) (by decide +kernel)) (by decide +kernel)

theorem s574 : Excludes 12 6 26 0x791b9bab685925574668785624022301 :=
  Frontier.carry false 0x4619696bab5925574668785624022301 0 0x896847 0x791b9bab685925574668785624022301 (early validSix 0x4619696bab5925574668785624022301 0x19696bab5925574668785624022301 0 (70,5,6,false,[4]) (by decide +kernel)) (by decide +kernel)

theorem s575 : Excludes 12 6 26 0x696b7b077a5925574668785624022301 :=
  Frontier.carry false 0x7bab5707796825574668785624022301 0 0xab9b8a7a675a 0x696b7b077a5925574668785624022301 (charge validSix 0x7bab5707796825574668785624022301 5 6 true 11 4 (by decide +kernel)) (by decide +kernel)

theorem s576 : Excludes 12 6 26 0x1b19696a7a5925574668785624022301 :=
  Frontier.carry false 0xb596a15491a9a184668785641132301 0 0x8957453b2412 0x1b19696a7a5925574668785624022301 (early validSix 0xb596a15491a9a184668785641132301 0x596a15491a9a184668785641132301 0 (11,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s577 : Excludes 12 6 26 0x6b19696a7a5925574668785624022301 :=
  Frontier.carry false 0xb6a1b491a9a57184668785641132301 0 0x89795937241605 0x6b19696a7a5925574668785624022301 (early validSix 0xb6a1b491a9a57184668785641132301 0x6a1b491a9a57184668785641132301 0 (11,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s578 : Excludes 12 6 26 0x89696b6a7a5925574668785624022301 :=
  Frontier.carry false 0xb3a1b491a9a57184668785641132301 0 0x89795937241605 0x89696b6a7a5925574668785624022301 (early validSix 0xb3a1b491a9a57184668785641132301 0x3a1b491a9a57184668785641132301 0 (11,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s579 : Excludes 12 6 26 0x7b099b6a9a5925574668785624022301 :=
  Frontier.carry false 0x4a9b05a6599a25574668785624022301 0 0xab6b5947 0x7b099b6a9a5925574668785624022301 (early validSix 0x4a9b05a6599a25574668785624022301 0x9b05a6599a25574668785624022301 0 (74,5,6,false,[4]) (by decide +kernel)) (by decide +kernel)

theorem s580 : Excludes 12 6 26 0x8a6b69799a5925574668785624022301 :=
  Frontier.carry false 0x578b676b6a9a25574668785624022301 0 0xab9a796959 0x8a6b69799a5925574668785624022301 (early validSix 0x578b676b6a9a25574668785624022301 0x8b676b6a9a25574668785624022301 0 (87,0,2,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s581 : Excludes 12 6 26 0x676b9b8a9a5925574668785624022301 :=
  Frontier.carry false 0x4a8b9ba6599a25574668785624022301 0 0x7a675947 0x676b9b8a9a5925574668785624022301 (early validSix 0x4a8b9ba6599a25574668785624022301 0x8b9ba6599a25574668785624022301 0 (74,5,6,false,[4]) (by decide +kernel)) (by decide +kernel)

theorem s582 : Excludes 12 6 26 0x676b099b9a5925574668785624022301 :=
  Frontier.carry false 0x4a9b05a6599a25574668785624022301 0 0xab7a675947 0x676b099b9a5925574668785624022301 (early validSix 0x4a9b05a6599a25574668785624022301 0x9b05a6599a25574668785624022301 0 (74,5,6,false,[4]) (by decide +kernel)) (by decide +kernel)

theorem s583 : Excludes 12 6 26 0x6b7b099b9a5925574668785624022301 :=
  Frontier.carry false 0x4a9b05a6599a25574668785624022301 0 0xab6a5947 0x6b7b099b9a5925574668785624022301 (early validSix 0x4a9b05a6599a25574668785624022301 0x9b05a6599a25574668785624022301 0 (74,5,6,false,[4]) (by decide +kernel)) (by decide +kernel)

theorem s584 : Excludes 12 6 26 0x6719696bab5925574668785624022301 :=
  Frontier.carry false 0x4619696bab5925574668785624022301 0 0x6747 0x6719696bab5925574668785624022301 (early validSix 0x4619696bab5925574668785624022301 0x19696bab5925574668785624022301 0 (70,5,6,false,[4]) (by decide +kernel)) (by decide +kernel)

theorem s585 : Excludes 12 6 26 0x89696a7aab5925574668785624022301 :=
  Frontier.carry false 0xa19490b9426a94a96486876542203210 0 0x9a8a7a695b4737261508 0x89696a7aab5925574668785624022301 (MirrorLayer.mirror 0x1a49099b24a6499a4668785624022301 0xa19490b9426a94a96486876542203210 (early validSix 0x1a49099b24a6499a4668785624022301 0x49099b24a6499a4668785624022301 0 (26,16,17,true,[10]) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem s586 : Excludes 12 6 26 0x69791b9bab5925574668785624022301 :=
  Frontier.carry false 0x4619696bab5925574668785624022301 0 0x47 0x69791b9bab5925574668785624022301 (early validSix 0x4619696bab5925574668785624022301 0x19696bab5925574668785624022301 0 (70,5,6,false,[4]) (by decide +kernel)) (by decide +kernel)

theorem s587 : Excludes 12 6 26 0xab7905599a6825574668785624022301 :=
  Frontier.carry false 0x5a9b45a6599a25574668785624022301 0 0x9a6857472402 0xab7905599a6825574668785624022301 (early validSix 0x5a9b45a6599a25574668785624022301 0x9b45a6599a25574668785624022301 0 (90,5,6,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s588 : Excludes 12 6 26 0x795b45599a6825574668785624022301 :=
  Frontier.carry false 0x5a45b65aab7925574668785624022301 0 0xab9a6857 0x795b45599a6825574668785624022301 (early validSix 0x5a45b65aab7925574668785624022301 0x45b65aab7925574668785624022301 0 (90,5,6,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s589 : Excludes 12 6 26 0x7a5b45599a6825574668785624022301 :=
  Frontier.carry false 0x7b47897b277a79486889672445022301 0 0xab896856 0x7a5b45599a6825574668785624022301 (early validSix 0x7b47897b277a79486889672445022301 0x47897b277a79486889672445022301 0 (123,6,8,false,[6]) (by decide +kernel)) (by decide +kernel)

theorem s590 : Excludes 12 6 26 0x67576bab077925574668785624022301 :=
  Frontier.carry false 0x7bab5707796825574668785624022301 0 0x8b7b67 0x67576bab077925574668785624022301 (charge validSix 0x7bab5707796825574668785624022301 5 6 true 11 4 (by decide +kernel)) (by decide +kernel)

theorem s591 : Excludes 12 6 26 0x6a055aab697925574668785624022301 :=
  Frontier.carry false 0x6b055aab697925574668785624022301 0 0xab 0x6a055aab697925574668785624022301 (early validSix 0x6b055aab697925574668785624022301 0x55aab697925574668785624022301 0 (107,0,2,true,[11]) (by decide +kernel)) (by decide +kernel)

theorem s592 : Excludes 12 6 26 0x6a575aab697925574668785624022301 :=
  Frontier.carry false 0x165aab69077925574668785624022301 0 0x6a3b251a05 0x6a575aab697925574668785624022301 (early validSix 0x165aab69077925574668785624022301 0x5aab69077925574668785624022301 0 (22,16,17,true,[6]) (by decide +kernel)) (by decide +kernel)

theorem s593 : Excludes 12 6 26 0x6b5606676a9a25574668785624022301 :=
  Frontier.carry false 0x9b7a5707796825574668785624022301 0 0xab8b7b67 0x6b5606676a9a25574668785624022301 (early validSix 0x9b7a5707796825574668785624022301 0x7a5707796825574668785624022301 0 (155,21,22,true,[11]) (by decide +kernel)) (by decide +kernel)

theorem s594 : Excludes 12 6 26 0x9b5606676a9a25574668785624022301 :=
  Frontier.carry false 0x9aab5707796825574668785624022301 0 0x8a7a67 0x9b5606676a9a25574668785624022301 (early validSix 0x9aab5707796825574668785624022301 0xab5707796825574668785624022301 0 (154,21,22,true,[10]) (by decide +kernel)) (by decide +kernel)

theorem s595 : Excludes 12 6 26 0x9b6b06676a9a25574668785624022301 :=
  Frontier.carry false 0x797a5707796825574668785624022301 0 0xab8b796b5b 0x9b6b06676a9a25574668785624022301 (early validSix 0x797a5707796825574668785624022301 0x7a5707796825574668785624022301 0 (121,0,2,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s596 : Excludes 12 6 26 0x9b576a077a9a25574668785624022301 :=
  Frontier.carry false 0x9aab5707796825574668785624022301 0 0x8a6a 0x9b576a077a9a25574668785624022301 (early validSix 0x9aab5707796825574668785624022301 0xab5707796825574668785624022301 0 (154,21,22,true,[10]) (by decide +kernel)) (by decide +kernel)

theorem s597 : Excludes 12 6 26 0x5b7b6a077a9a25574668785624022301 :=
  Frontier.carry false 0x9b7a5707796825574668785624022301 0 0xab8b6b57 0x5b7b6a077a9a25574668785624022301 (early validSix 0x9b7a5707796825574668785624022301 0x7a5707796825574668785624022301 0 (155,21,22,true,[11]) (by decide +kernel)) (by decide +kernel)

theorem s598 : Excludes 12 6 26 0x8b597b9b077a9a574668785624022301 :=
  Frontier.carry false 0x17b599b499a57184668785641132301 0 0x8b6b473a291604 0x8b597b9b077a9a574668785624022301 (early validSix 0x17b599b499a57184668785641132301 0x7b599b499a57184668785641132301 0 (1,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s599 : Excludes 12 6 26 0x6b9b7b27799a68594668785624022301 :=
  Frontier.carry false 0x5a8b9b4b24a6499a4668785624022301 0 0x6847 0x6b9b7b27799a68594668785624022301 (early validSix 0x5a8b9b4b24a6499a4668785624022301 0x8b9b4b24a6499a4668785624022301 0 (90,5,6,false,[5]) (by decide +kernel)) (by decide +kernel)

theorem s600 : Excludes 12 6 26 0x79099b27799a68594668785624022301 :=
  Frontier.carry false 0x579b27799a6805594668785624022301 0 0xab7959 0x79099b27799a68594668785624022301 (early validSix 0x579b27799a6805594668785624022301 0x9b27799a6805594668785624022301 0 (87,0,5,false,[5]) (by decide +kernel)) (by decide +kernel)

theorem s601 : Excludes 12 6 26 0x9b7a055725599a684668785624022301 :=
  Frontier.carry false 0x1a6b7b077a5925574668785624022301 0 0x9b8b7868573613 0x9b7a055725599a684668785624022301 (early validSix 0x1a6b7b077a5925574668785624022301 0x6b7b077a5925574668785624022301 0 (26,16,17,true,[10]) (by decide +kernel)) (by decide +kernel)

theorem s602 : Excludes 12 6 26 0x599b7a5725599a684668785624022301 :=
  Frontier.carry false 0x5a9b45a6599a25574668785624022301 0 0xab79685747 0x599b7a5725599a684668785624022301 (early validSix 0x5a9b45a6599a25574668785624022301 0x9b45a6599a25574668785624022301 0 (90,5,6,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s603 : Excludes 12 6 26 0x6bab795b25599a684668785624022301 :=
  Frontier.carry false 0x598bab4b24a6499a4668785624022301 0 0x685747 0x6bab795b25599a684668785624022301 (early validSix 0x598bab4b24a6499a4668785624022301 0x8bab4b24a6499a4668785624022301 0 (89,20,23,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s604 : Excludes 12 6 26 0x5759099b25599a684668785624022301 :=
  Frontier.carry false 0x30b3b6a694a1a9816486876514313210 0 0x9b7a685b46362a1208 0x5759099b25599a684668785624022301 (MirrorLayer.mirror 0x33b6b6a491a9a184668785641132301 0x30b3b6a694a1a9816486876514313210 (early validSix 0x33b6b6a491a9a184668785641132301 0x3b6b6a491a9a184668785641132301 0 (3,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem s605 : Excludes 12 6 26 0x7959099b25599a684668785624022301 :=
  Frontier.carry false 0x4959099ba625599a4668785624022301 0 0x6847 0x7959099b25599a684668785624022301 (early validSix 0x4959099ba625599a4668785624022301 0x59099ba625599a4668785624022301 0 (73,5,6,false,[4]) (by decide +kernel)) (by decide +kernel)

theorem s606 : Excludes 12 6 26 0x56066b256979599a4668785624022301 :=
  Frontier.carry false 0x5b49099b24a6499a4668785624022301 0 0x695747 0x56066b256979599a4668785624022301 (early validSix 0x5b49099b24a6499a4668785624022301 0x49099b24a6499a4668785624022301 0 (91,5,6,false,[5]) (by decide +kernel)) (by decide +kernel)

theorem s607 : Excludes 12 6 26 0x5b4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x5b4557141a19184668785641132301 0 [(5,0x0,0x55b4557141a19184668785641132301),(37,0x1202,0x55b4557141a19184668785641132301),(59,0x0,0x3b5b4557141a19184668785641132301),(122,0x0,0x7a5b4557141a19184668785641132301),(123,0x0,0x7b5b4557141a19184668785641132301),(171,0xab9b6a5b4a38231801,0x96b6a6a9869552756486876542203210)] [] [(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[]),(90,4,5,false,[]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(107,21,23,true,[11]),(121,16,18,true,[3]),(154,20,21,true,[10]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s322,s322,s323,s324,s325,MirrorLayer.mirror 0x696b6a9a685925574668785624022301 0x96b6a6a9869552756486876542203210 s571 (by decide +kernel),trivial⟩

theorem s608 : Excludes 12 6 26 0x7a4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x7a4557141a19184668785641132301 0 [(58,0x0,0x3a7a4557141a19184668785641132301),(91,0x0,0x7a5b4557141a19184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(86,4,9,false,[]),(87,5,7,false,[5]),(89,4,5,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,5,7,false,[7]),(123,5,7,false,[7]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s326,s324,trivial⟩

theorem s609 : Excludes 12 6 26 0x7b4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x7b4557141a19184668785641132301 0 [(59,0x0,0x3b7b4557141a19184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,4,9,false,[]),(87,4,5,false,[5]),(89,4,5,false,[]),(90,4,5,false,[]),(91,4,9,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(107,21,22,true,[11]),(121,5,7,false,[7]),(122,5,7,false,[7]),(154,20,21,true,[10]),(155,16,4,true,[3,11]),(171,21,22,true,[11])]
    (by decide +kernel) ⟨s327,trivial⟩

theorem s610 : Excludes 12 6 26 0xab4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0xab4557141a19184668785641132301 0 [(59,0x0,0x3bab4557141a19184668785641132301),(122,0xab9a7b6a564a38231801,0xb7b9a6a9869552756486876542203210)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,4,9,false,[]),(87,4,9,false,[]),(89,4,5,false,[]),(90,5,9,false,[5]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,true,[3]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s328,MirrorLayer.mirror 0x7b9b6a9a685925574668785624022301 0xb7b9a6a9869552756486876542203210 s572 (by decide +kernel),trivial⟩

theorem s611 : Excludes 12 6 26 0x3a7a57141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7a57141a19184668785641132301 0 [(69,0x0,0x3a7a4557141a19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(52,16,4,false,[]),(54,16,26,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,16,26,true,[11]),(70,16,9,false,[]),(71,16,9,false,[4]),(75,4,9,false,[4]),(103,5,7,false,[5,6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,5,7,false,[5,7]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s326,trivial⟩

theorem s612 : Excludes 12 6 26 0x3b7b57141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b7b57141a19184668785641132301 0 [(58,0x897a58463b231901,0xb7969770a79552756486876542203210),(69,0x0,0x3b7b4557141a19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(52,4,9,false,[3]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(70,16,9,false,[]),(71,16,16,false,[4]),(74,0,1,false,[0]),(103,5,7,false,[5,6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,5,7,false,[5,7]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x7b6979077a5925574668785624022301 0xb7969770a79552756486876542203210 s542 (by decide +kernel),s327,trivial⟩

theorem s613 : Excludes 12 6 26 0x3bab57141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3bab57141a19184668785641132301 0 [(69,0x0,0x3bab4557141a19184668785641132301),(122,0xab9a8a7b584639231a01,0xb790b9a6a99552756486876542203210)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(52,16,4,false,[]),(54,16,26,true,[6]),(55,16,26,true,[7]),(57,16,18,true,[9]),(58,16,16,false,[]),(70,16,9,false,[]),(71,4,9,false,[4]),(74,16,9,false,[4]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s328,MirrorLayer.mirror 0x7b099b6a9a5925574668785624022301 0xb790b9a6a99552756486876542203210 s579 (by decide +kernel),trivial⟩

theorem s614 : Excludes 12 6 26 0x3a7a15571a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7a15571a19184668785641132301 0 [(69,0x0,0x3a7a4557141a19184668785641132301),(71,0x0,0x473a7a15571a19184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(7,0,1,false,[0,4]),(9,0,1,false,[0,4]),(11,0,1,false,[0,4]),(35,2,3,false,[2,4]),(37,16,9,false,[2]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,16,21,false,[]),(43,2,3,false,[2,4]),(53,16,16,false,[]),(54,16,26,true,[6]),(55,16,16,false,[]),(57,16,21,true,[9]),(59,16,26,true,[11]),(86,16,9,false,[]),(87,5,7,false,[5]),(89,16,18,false,[]),(91,5,9,false,[5]),(103,5,7,false,[6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,5,7,false,[7]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s326,s330,trivial⟩

theorem s615 : Excludes 12 6 26 0x477a15571a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x477a15571a19184668785641132301 0 [(58,0x0,0x473a7a15571a19184668785641132301),(123,0xab897b6a584a39231901,0xa8b69697a99552756486876542203210)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(86,4,9,false,[]),(87,5,7,false,[5]),(89,4,5,false,[]),(91,5,9,false,[5]),(103,5,7,false,[]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,5,7,false,[]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s330,MirrorLayer.mirror 0x8a6b69799a5925574668785624022301 0xa8b69697a99552756486876542203210 s580 (by decide +kernel),trivial⟩

theorem s616 : Excludes 12 6 26 0x3b7b15571a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b7b15571a19184668785641132301 0 [(58,0x897a58463b231901,0xb7989770a79552756486876542203210),(69,0x0,0x3b7b4557141a19184668785641132301),(71,0x0,0x473b7b15571a19184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(7,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(35,2,3,false,[2,4]),(37,16,9,false,[2]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(53,16,9,false,[]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,16,21,true,[9]),(86,16,9,false,[]),(87,16,18,false,[5]),(89,16,18,false,[]),(90,16,5,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,5,7,false,[7]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x7b8979077a5925574668785624022301 0xb7989770a79552756486876542203210 s545 (by decide +kernel),s327,s331,trivial⟩

#print axioms s616
end JointLayer
