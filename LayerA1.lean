import ChargeStep
import MirrorLayer
import LayerReplay

/-! Shared exclusions on the twelve-wire balanced layer.
Every branch uses the full image of the indicated prefix. -/

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

namespace JointLayer
open Packed LastLayer StageCharges

def pairs : List Nat := [1,2,3,4,5,6,7,8,9,10,11,18,19,20,21,22,23,24,25,26,27,35,36,37,38,39,40,41,42,43,52,53,54,55,56,57,58,59,69,70,71,72,73,74,75,86,87,88,89,90,91,103,104,105,106,107,120,121,122,123,137,138,139,154,155,171]
theorem complete : Complete 12 pairs := by decide +kernel

theorem s0 : Excludes 12 6 26 0x9a37353a3b7b477a141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x9a37353a3b7b477a141519184668785641132301 0 [] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(41,2,3,false,[2]),(86,20,21,true,[6]),(87,16,4,false,[]),(89,4,26,true,[9]),(103,5,6,false,[6]),(105,20,21,true,[9]),(121,16,18,false,[])]
    (by decide +kernel) trivial

theorem s1 : Excludes 12 6 26 0x5b1335370557455bab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x5b1335370557455bab1519184668785641132301 2 [] [] [(35,16,26,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,26,false,[]),(54,21,23,true,[6]),(57,16,18,false,[]),(58,0,18,false,[3]),(86,21,23,true,[6]),(89,16,17,true,[9]),(90,16,17,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) trivial

theorem s2 : Excludes 12 6 26 0x52575ab3055b4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x52575ab3055b4557141a19184668785641132301 2 [] [] [(38,18,19,true,[6]),(39,2,3,false,[]),(41,18,19,true,[9]),(43,18,19,true,[11]),(103,2,3,true,[7]),(105,0,10,true,[9]),(107,18,27,true,[11]),(121,16,4,true,[9]),(123,2,3,true,[11]),(155,0,10,true,[11])]
    (by decide +kernel) trivial

theorem s3 : Excludes 12 6 26 0xab7b5ab3055b4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0xab7b5ab3055b4557141a19184668785641132301 2 [] [] [(37,0,1,false,[2]),(38,2,3,false,[2]),(39,16,17,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(86,21,23,true,[6]),(87,0,1,false,[5]),(89,18,21,false,[]),(90,16,27,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,16,17,false,[]),(154,16,4,true,[10])]
    (by decide +kernel) trivial

theorem s4 : Excludes 12 6 26 0x1706676bab577b27799a68574668785624022301 :=
  LayerReplay.replay validSix complete 0x1706676bab577b27799a68574668785624022301 1 [] [(22,0x9a8a784634,0x1356691b066b6a9a685925574668785624022301)] [(19,16,17,true,[3]),(20,5,6,false,[1]),(25,21,22,true,[9]),(26,9,10,false,[1]),(52,5,6,false,[3]),(54,5,11,false,[]),(57,18,19,true,[9]),(58,9,10,false,[3]),(70,5,6,false,[4]),(73,5,6,false,[4]),(74,5,6,false,[4]),(105,0,2,false,[]),(106,9,10,false,[6]),(154,9,10,false,[9])]
    (by decide +kernel) trivial

theorem s5 : Excludes 12 6 26 0x1356691b066b6a9a685925574668785624022301 :=
  early validSix 0x1356691b066b6a9a685925574668785624022301 0x56691b066b6a9a685925574668785624022301 0 (19,16,17,true,[3]) (by decide +kernel)

theorem s6 : Excludes 12 6 26 0x9babb3055b4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x9babb3055b4557141a19184668785641132301 2 [(87,0x9a8a7845382412,0x1356691b066b6a9a685925574668785624022301),(90,0x8a45382412,0x1356691b066b6a9a685925574668785624022301),(122,0x8a675645382412,0x1356691b066b6a9a685925574668785624022301)] [] [(37,0,1,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,21,23,true,[6]),(89,25,26,true,[9]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,25,26,true,[9]),(154,20,21,false,[])]
    (by decide +kernel) ⟨s5,s5,s5,trivial⟩

theorem s7 : Excludes 12 6 26 0x573b05ab5b4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x573b05ab5b4557141a19184668785641132301 2 [(55,0x9a573525,0xab7b5ab3055b4557141a19184668785641132301)] [] [(35,2,3,false,[2]),(37,0,1,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,5,7,false,[3]),(54,16,26,true,[6]),(57,16,16,true,[9]),(58,16,16,false,[]),(86,5,7,false,[5]),(89,16,18,false,[]),(90,16,18,false,[5]),(103,16,17,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,17,true,[9]),(122,16,17,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s3,trivial⟩

theorem s8 : Excludes 12 6 26 0x9bab353b3a3714175719184668785641132301 :=
  LayerReplay.replay validSix complete 0x9bab353b3a3714175719184668785641132301 0 [] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(36,16,26,false,[2]),(37,16,16,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(69,16,16,false,[4]),(70,16,9,false,[]),(73,0,4,false,[0]),(74,16,9,false,[4]),(86,16,10,false,[]),(89,16,18,false,[]),(90,16,5,false,[]),(105,16,10,true,[9]),(106,21,23,true,[10]),(154,20,21,false,[])]
    (by decide +kernel) trivial

theorem s9 : Excludes 12 6 26 0x36133a7a011aab455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x36133a7a011aab455719184668785641132301 1 [] [] [(18,0,1,false,[1]),(19,0,1,false,[1]),(21,0,1,false,[1]),(23,0,1,false,[1]),(25,0,1,false,[]),(27,0,1,false,[]),(35,2,3,false,[2]),(37,16,17,false,[2]),(39,16,17,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,17,false,[]),(55,16,17,false,[3]),(57,16,10,true,[9]),(59,26,27,true,[11]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,16,17,false,[5]),(121,16,18,false,[]),(123,0,9,false,[1]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s10 : Excludes 12 6 26 0x2557151b0117477a5719184668785641132301 :=
  ChargeStep.useChild 0x2557151b0117477a5719184668785641132301 0x52575ab3055b4557141a19184668785641132301 0x4524 19 (by decide +kernel) (s2)

theorem s11 : Excludes 12 6 26 0x3757151b0117477a5719184668785641132301 :=
  ChargeStep.useChild 0x3757151b0117477a5719184668785641132301 0x52575ab3055b4557141a19184668785641132301 0x6736 5 (by decide +kernel) (s2)

theorem s12 : Excludes 12 6 26 0x3614133a7a011aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3614133a7a011aab5719184668785641132301 2 [] [] [(35,2,3,false,[2]),(36,0,1,false,[2]),(39,16,17,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(52,0,1,false,[3]),(55,16,17,false,[3]),(57,0,10,true,[9]),(59,26,27,true,[11]),(71,0,1,false,[4]),(73,0,1,false,[]),(75,0,1,false,[]),(121,16,18,false,[]),(123,0,9,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s13 : Excludes 12 6 26 0x1217473b7b011aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x1217473b7b011aab5719184668785641132301 2 [] [] [(35,4,26,false,[]),(38,18,19,true,[6]),(39,2,3,false,[]),(41,18,19,true,[9]),(42,18,19,true,[10]),(54,0,18,true,[6]),(55,16,17,true,[7]),(57,16,16,true,[9]),(58,16,9,false,[]),(103,16,17,true,[7]),(105,0,10,true,[9]),(106,21,23,true,[10]),(121,16,17,true,[9]),(122,16,17,true,[10]),(154,0,10,false,[])]
    (by decide +kernel) trivial

theorem s14 : Excludes 12 6 26 0x151a0117473b7bab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x151a0117473b7bab5719184668785641132301 2 [] [] [(35,2,3,false,[2]),(37,16,21,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,16,false,[]),(54,0,18,true,[6]),(55,0,1,true,[7]),(57,16,16,true,[9]),(58,16,17,true,[10]),(86,0,18,false,[]),(87,16,18,false,[5]),(89,5,10,false,[5]),(90,0,18,false,[5]),(103,21,23,true,[7]),(105,16,10,true,[9]),(106,16,17,true,[10]),(121,16,18,false,[]),(122,16,17,true,[10]),(154,16,17,true,[10])]
    (by decide +kernel) trivial

theorem s15 : Excludes 12 6 26 0x366b6a3937171a9a4557184668785641132301 :=
  LayerReplay.replay validSix complete 0x366b6a3937171a9a4557184668785641132301 0 [(155,0x9b8a6a5948271602,0x2575a53b50b5547541a191816486876514313210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(21,16,16,false,[1]),(22,16,9,false,[1]),(25,16,16,false,[]),(27,5,7,false,[1]),(37,16,4,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(86,16,4,false,[5]),(89,16,4,false,[]),(91,16,18,false,[]),(105,5,11,false,[]),(107,16,9,false,[])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x52575ab3055b4557141a19184668785641132301 0x2575a53b50b5547541a191816486876514313210 s2 (by decide +kernel),trivial⟩

theorem s16 : Excludes 12 6 26 0x3b151a01171bab477957184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b151a01171bab477957184668785641132301 2 [(57,0x9a8a796a5a4b361803,0xbab7a53b50b5547541a191816486876514313210)] [] [(35,16,4,false,[]),(37,16,21,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(53,16,18,false,[]),(54,16,16,true,[6]),(55,16,18,false,[]),(58,0,18,false,[]),(86,0,18,false,[]),(87,5,10,false,[5]),(89,0,1,false,[]),(90,0,18,false,[5]),(103,20,21,true,[7]),(105,21,22,true,[9]),(106,16,17,true,[10]),(121,21,22,true,[9]),(122,16,17,true,[10]),(154,16,17,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0xab7b5ab3055b4557141a19184668785641132301 0xbab7a53b50b5547541a191816486876514313210 s3 (by decide +kernel),trivial⟩

theorem s17 : Excludes 12 6 26 0x366b6a393717491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x366b6a393717491a9a57184668785641132301 0 [(155,0x9b8a6a5948271602,0x2575a53b50b5547541a191816486876514313210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(22,4,9,false,[1]),(25,16,16,false,[]),(27,5,7,false,[1,5]),(38,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(105,5,11,false,[5]),(107,4,9,false,[])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x52575ab3055b4557141a19184668785641132301 0x2575a53b50b5547541a191816486876514313210 s2 (by decide +kernel),trivial⟩

theorem s18 : Excludes 12 6 26 0x353b6b6a1519491a9a57184668785641132301 :=
  ChargeStep.useChild 0x353b6b6a1519491a9a57184668785641132301 0x9a37353a3b7b477a141519184668785641132301 0x67 3 (by decide +kernel) (s0)

theorem s19 : Excludes 12 6 26 0x55a151b133979499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x55a151b133979499a57184668785641132301 2 [] [] [(35,16,21,false,[]),(37,0,1,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(43,2,3,false,[2]),(53,18,21,false,[]),(54,0,1,true,[6]),(55,16,16,false,[]),(59,5,11,false,[]),(86,21,23,true,[6]),(87,16,18,false,[5]),(91,25,27,true,[10,11]),(103,4,9,false,[6]),(107,20,21,true,[3,11]),(123,16,18,false,[])]
    (by decide +kernel) trivial

theorem s20 : Excludes 12 6 26 0x17013bab19599b499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x17013bab19599b499a57184668785641132301 1 [(55,0x453513,0x5b1335370557455bab1519184668785641132301),(57,0x9a673624,0x1356691b066b6a9a685925574668785624022301)] [] [(18,0,1,false,[1]),(19,0,1,false,[1]),(22,5,7,false,[1]),(25,0,1,false,[]),(26,16,18,false,[1]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,25,true,[6]),(58,16,16,false,[]),(103,16,17,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,17,true,[9]),(122,16,17,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s1,s5,trivial⟩

theorem s21 : Excludes 12 6 26 0x101535393a7aab499a57184668785641132301 :=
  ChargeStep.useChild 0x101535393a7aab499a57184668785641132301 0x9a37353a3b7b477a141519184668785641132301 0x6956 27 (by decide +kernel) (s0)

theorem s22 : Excludes 12 6 26 0x505915133b7b477a9a57184668785641132301 :=
  ChargeStep.useChild 0x505915133b7b477a9a57184668785641132301 0x9a37353a3b7b477a141519184668785641132301 0x4535 26 (by decide +kernel) (s0)

theorem s23 : Excludes 12 6 26 0x13173936133b9b59499a184668785641132301 :=
  LayerReplay.replay validSix complete 0x13173936133b9b59499a184668785641132301 0 [(53,0x9a7a675a4536261404,0x1706676bab577b27799a68574668785624022301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,16,21,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(55,16,11,false,[]),(57,16,21,false,[]),(58,21,11,false,[3]),(121,20,21,true,[9]),(122,21,25,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s4,trivial⟩

theorem s24 : Excludes 12 6 26 0x6bab577b7a0779685925574668785624022301 :=
  LayerReplay.replay validSix complete 0x6bab577b7a0779685925574668785624022301 1 [] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(22,16,17,true,[6]),(23,20,9,false,[1]),(26,10,11,false,[1]),(52,5,6,false,[3]),(54,0,20,true,[6]),(55,20,9,false,[3]),(58,10,11,false,[3]),(70,0,26,false,[]),(71,0,26,false,[4]),(74,5,6,false,[4]),(103,20,9,false,[6]),(106,20,21,false,[]),(122,4,5,false,[])]
    (by decide +kernel) trivial

theorem s25 : Excludes 12 6 26 0x1969099b6a7a5725599a684668785624022301 :=
  LayerReplay.replay validSix complete 0x1969099b6a7a5725599a684668785624022301 1 [(86,0xab9a8a7a,0x1706676bab577b27799a68574668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(22,16,17,false,[]),(23,9,10,false,[1]),(27,16,17,true,[11]),(52,5,6,false,[3]),(54,0,11,false,[3]),(55,9,10,false,[3]),(59,18,19,true,[11]),(70,16,17,false,[4]),(71,4,7,false,[4,5]),(75,5,6,false,[4]),(103,16,17,false,[6]),(107,0,0,false,[]),(123,4,7,false,[5])]
    (by decide +kernel) ⟨s4,trivial⟩

theorem s26 : Excludes 12 6 26 0x6a9a796b099b5b25599a684668785624022301 :=
  LayerReplay.replay validSix complete 0x6a9a796b099b5b25599a684668785624022301 1 [(87,0x9a897969,0x1706676bab577b27799a68574668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,2,5,false,[]),(22,16,17,true,[6]),(25,9,10,false,[1]),(52,5,6,false,[3]),(53,0,5,false,[]),(54,18,19,true,[6]),(57,9,10,false,[3]),(69,0,2,false,[4]),(70,5,6,false,[4]),(73,5,6,false,[4]),(86,4,5,false,[5]),(89,0,2,false,[]),(105,9,10,false,[6])]
    (by decide +kernel) ⟨s4,trivial⟩

theorem s27 : Excludes 12 6 26 0x5671799b343b3a5a1519184668785641132301 :=
  early validSix 0x5671799b343b3a5a1519184668785641132301 0x71799b343b3a5a1519184668785641132301 0 (86,5,9,false,[5]) (by decide +kernel)

theorem s28 : Excludes 12 6 26 0x1326691b6b6a9a684a04494668785624022301 :=
  early validSix 0x1326691b6b6a9a684a04494668785624022301 0x26691b6b6a9a684a04494668785624022301 0 (19,16,17,true,[3]) (by decide +kernel)

theorem s29 : Excludes 12 6 26 0x1926691b6b6a9a684a04494668785624022301 :=
  early validSix 0x1926691b6b6a9a684a04494668785624022301 0x26691b6b6a9a684a04494668785624022301 0 (25,25,26,true,[9]) (by decide +kernel)

theorem s30 : Excludes 12 6 26 0x23141a19696bab684a04494668785624022301 :=
  early validSix 0x23141a19696bab684a04494668785624022301 0x141a19696bab684a04494668785624022301 0 (35,0,0,false,[]) (by decide +kernel)

theorem s31 : Excludes 12 6 26 0x46141a19696bab684a04494668785624022301 :=
  early validSix 0x46141a19696bab684a04494668785624022301 0x141a19696bab684a04494668785624022301 0 (70,0,1,false,[]) (by decide +kernel)

theorem s32 : Excludes 12 6 26 0x5819898bab24b64aab04494668785624022301 :=
  early validSix 0x5819898bab24b64aab04494668785624022301 0x19898bab24b64aab04494668785624022301 0 (88,5,6,false,[5]) (by decide +kernel)

theorem s33 : Excludes 12 6 26 0x2a6842164619696bab04494668785624022301 :=
  early validSix 0x2a6842164619696bab04494668785624022301 0x6842164619696bab04494668785624022301 0 (42,9,10,false,[2]) (by decide +kernel)

theorem s34 : Excludes 12 6 26 0x354814244619696bab04494668785624022301 :=
  early validSix 0x354814244619696bab04494668785624022301 0x4814244619696bab04494668785624022301 0 (53,5,6,false,[3]) (by decide +kernel)

theorem s35 : Excludes 12 6 26 0x34161b066b6a9a685925574668785624022301 :=
  early validSix 0x34161b066b6a9a685925574668785624022301 0x161b066b6a9a685925574668785624022301 0 (52,5,6,false,[3]) (by decide +kernel)

theorem s36 : Excludes 12 6 26 0x39161b066b6a9a685925574668785624022301 :=
  early validSix 0x39161b066b6a9a685925574668785624022301 0x161b066b6a9a685925574668785624022301 0 (57,18,19,true,[9]) (by decide +kernel)

theorem s37 : Excludes 12 6 26 0x191b06696b6a9a685925574668785624022301 :=
  early validSix 0x191b06696b6a9a685925574668785624022301 0x1b06696b6a9a685925574668785624022301 0 (25,10,11,false,[1]) (by decide +kernel)

theorem s38 : Excludes 12 6 26 0x191b07796b6a9a685925574668785624022301 :=
  early validSix 0x191b07796b6a9a685925574668785624022301 0x1b07796b6a9a685925574668785624022301 0 (25,21,22,true,[9]) (by decide +kernel)

theorem s39 : Excludes 12 6 26 0x361b07796b6a9a685925574668785624022301 :=
  early validSix 0x361b07796b6a9a685925574668785624022301 0x1b07796b6a9a685925574668785624022301 0 (54,10,11,false,[3]) (by decide +kernel)

theorem s40 : Excludes 12 6 26 0x16577b0789696a7a5925574668785624022301 :=
  early validSix 0x16577b0789696a7a5925574668785624022301 0x577b0789696a7a5925574668785624022301 0 (22,16,17,true,[6]) (by decide +kernel)

theorem s41 : Excludes 12 6 26 0x4b747b6a7a5707796825574668785624022301 :=
  early validSix 0x4b747b6a7a5707796825574668785624022301 0x747b6a7a5707796825574668785624022301 0 (75,5,6,false,[]) (by decide +kernel)

theorem s42 : Excludes 12 6 26 0x9b747b6a7a5707796825574668785624022301 :=
  early validSix 0x9b747b6a7a5707796825574668785624022301 0x747b6a7a5707796825574668785624022301 0 (155,21,22,true,[11]) (by decide +kernel)

theorem s43 : Excludes 12 6 26 0x156b455aab7a07796825574668785624022301 :=
  early validSix 0x156b455aab7a07796825574668785624022301 0x6b455aab7a07796825574668785624022301 0 (21,16,17,true,[5]) (by decide +kernel)

theorem s44 : Excludes 12 6 26 0x141b066b6a7a5725599a684668785624022301 :=
  early validSix 0x141b066b6a7a5725599a684668785624022301 0x1b066b6a7a5725599a684668785624022301 0 (20,5,6,false,[1]) (by decide +kernel)

theorem s45 : Excludes 12 6 26 0x74799b3b3a5a141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x74799b3b3a5a141519184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(52,5,7,false,[3]),(53,5,9,false,[3]),(54,21,23,true,[6]),(57,20,21,false,[]),(69,16,9,false,[4]),(70,5,7,false,[]),(73,16,4,false,[]),(86,5,9,false,[5]),(89,16,18,false,[]),(105,16,23,true,[9])]
    (by decide +kernel) trivial

theorem s46 : Excludes 12 6 26 0x476b3b7b3a5a141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x476b3b7b3a5a141519184668785641132301 0 [] [(103,0x79695946261505,0x141b066b6a9a685925574668785624022301)] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(37,16,27,false,[2]),(38,2,3,false,[2]),(39,16,26,false,[2]),(41,16,21,false,[]),(53,16,27,false,[]),(54,21,23,false,[]),(55,5,7,false,[3]),(57,20,21,true,[9]),(86,5,9,false,[5]),(87,16,5,false,[5]),(89,16,18,false,[]),(105,20,21,true,[9]),(121,16,18,false,[])]
    (by decide +kernel) trivial

theorem s47 : Excludes 12 6 26 0x3a9b5aab477a141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a9b5aab477a141519184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(54,21,23,true,[6]),(55,4,7,false,[]),(57,25,26,true,[9]),(103,5,7,false,[]),(105,20,23,true,[9]),(121,25,26,true,[9])]
    (by decide +kernel) trivial

theorem s48 : Excludes 12 6 26 0x9b453a5aab177a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b453a5aab177a1519184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(53,16,4,false,[]),(54,21,23,true,[6]),(55,16,7,false,[]),(57,25,26,true,[9]),(86,16,11,false,[]),(87,16,16,false,[5]),(89,4,5,false,[]),(103,5,7,false,[6]),(105,20,23,true,[9]),(121,5,7,false,[7])]
    (by decide +kernel) trivial

theorem s49 : Excludes 12 6 26 0x9b371557455bab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b371557455bab1519184668785641132301 0 [(58,0x9a8b67584a362b1903,0x6175b7709896a6a79552756486876542203210)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,16,5,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(53,16,5,false,[]),(54,21,23,true,[6]),(57,25,26,true,[9]),(86,16,9,false,[]),(89,16,7,false,[]),(90,16,16,false,[5]),(105,20,21,true,[9]),(106,21,23,true,[10]),(154,20,21,false,[])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x16577b0789696a7a5925574668785624022301 0x6175b7709896a6a79552756486876542203210 s40 (by decide +kernel),trivial⟩

theorem s50 : Excludes 12 6 26 0x53a7a5b4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x53a7a5b4557141a19184668785641132301 2 [] [] [(35,2,3,false,[2]),(37,0,1,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,26,true,[5]),(54,16,26,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,0,1,true,[11]),(86,21,23,true,[6]),(87,5,7,false,[5]),(89,20,21,true,[9]),(91,0,1,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,5,7,false,[7]),(155,20,21,true,[11])]
    (by decide +kernel) trivial

theorem s51 : Excludes 12 6 26 0x3b05ab5b4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b05ab5b4557141a19184668785641132301 2 [(87,0x0,0x573b05ab5b4557141a19184668785641132301)] [] [(35,2,3,false,[2]),(37,0,1,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,26,true,[5]),(54,16,26,true,[6]),(55,16,26,true,[7]),(57,16,16,true,[9]),(58,16,16,false,[]),(86,21,23,true,[6]),(89,20,21,true,[9]),(90,26,27,true,[10]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,26,27,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s7,trivial⟩

theorem s52 : Excludes 12 6 26 0xab343b3a3714175719184668785641132301 :=
  LayerReplay.replay validSix complete 0xab343b3a3714175719184668785641132301 0 [(107,0x9b8b786759463b231801,0xb6ba75b7a77097869552756486876542203210)] [(155,0x8a78694936261505,0x141b066b6a9a685925574668785624022301)] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(36,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(70,9,10,false,[]),(73,16,18,false,[]),(74,4,9,false,[]),(105,16,10,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x6bab577b7a0779685925574668785624022301 0xb6ba75b7a77097869552756486876542203210 s24 (by decide +kernel),trivial⟩

theorem s53 : Excludes 12 6 26 0xab353b3a3714175719184668785641132301 :=
  LayerReplay.replay validSix complete 0xab353b3a3714175719184668785641132301 0 [(107,0x8978574735271505,0x23141a19696bab684a04494668785624022301),(155,0x0,0x9bab353b3a3714175719184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(36,2,3,false,[2]),(37,16,16,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(69,16,16,false,[4]),(70,16,9,false,[]),(74,16,9,false,[4]),(86,16,10,false,[]),(89,16,18,false,[]),(90,16,5,false,[]),(105,16,10,true,[9]),(106,21,23,true,[10]),(154,4,5,true,[10])]
    (by decide +kernel) ⟨s30,s8,trivial⟩

theorem s54 : Excludes 12 6 26 0x6bab4b343a37175719184668785641132301 :=
  LayerReplay.replay validSix complete 0x6bab4b343a37175719184668785641132301 0 [(20,0x9b8b786759463b231801,0xb6ba75b7a77097869552756486876542203210),(69,0x8978574735271205,0x23141a19696bab684a04494668785624022301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(36,16,16,false,[2]),(38,16,2,false,[2]),(41,16,2,false,[2]),(42,16,2,false,[2]),(70,4,10,false,[4]),(73,16,18,false,[]),(74,0,1,false,[0]),(105,20,21,true,[9]),(106,21,23,false,[]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x6bab577b7a0779685925574668785624022301 0xb6ba75b7a77097869552756486876542203210 s24 (by decide +kernel),s30,trivial⟩

theorem s55 : Excludes 12 6 26 0x144aab343a37175719184668785641132301 :=
  LayerReplay.replay validSix complete 0x144aab343a37175719184668785641132301 0 [(107,0x9b8b786759463b231801,0xb6ba75b7a77097869552756486876542203210),(155,0x8978675735271505,0x23141a19696bab684a04494668785624022301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(36,16,9,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(70,5,7,false,[4,5]),(73,16,18,false,[]),(74,16,9,false,[]),(105,16,10,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x6bab577b7a0779685925574668785624022301 0xb6ba75b7a77097869552756486876542203210 s24 (by decide +kernel),s30,trivial⟩

theorem s56 : Excludes 12 6 26 0x6bab133b3a37175719184668785641132301 :=
  ChargeStep.useChild 0x6bab133b3a37175719184668785641132301 0xb6ba75b7a77097869552756486876542203210 0x9b7867594b36231801 4 (by decide +kernel) (MirrorLayer.mirror 0x6bab577b7a0779685925574668785624022301 0xb6ba75b7a77097869552756486876542203210 s24 (by decide +kernel))

theorem s57 : Excludes 12 6 26 0x9bab133b3a37175719184668785641132301 :=
  ChargeStep.useChild 0x9bab133b3a37175719184668785641132301 0x23141a19696bab684a04494668785624022301 0x897867574534271505 4 (by decide +kernel) (s30)

theorem s58 : Excludes 12 6 26 0x6bab343b3a37175719184668785641132301 :=
  LayerReplay.replay validSix complete 0x6bab343b3a37175719184668785641132301 0 [(20,0x9b8b786759463b231801,0xb6ba75b7a77097869552756486876542203210)] [(69,0x8a78695946352605,0x141b066b6a9a685925574668785624022301)] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(36,16,4,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(70,4,10,false,[4]),(73,16,18,false,[]),(74,0,1,false,[0]),(105,16,10,true,[9]),(106,21,23,false,[]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x6bab577b7a0779685925574668785624022301 0xb6ba75b7a77097869552756486876542203210 s24 (by decide +kernel),trivial⟩

theorem s59 : Excludes 12 6 26 0x55b15133a7a455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x55b15133a7a455719184668785641132301 2 [] [] [(35,2,3,false,[2]),(37,0,1,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,26,true,[5]),(54,0,1,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,0,1,true,[11]),(86,21,23,true,[6]),(87,5,7,false,[5]),(89,20,21,true,[9]),(91,0,1,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,5,7,false,[7]),(155,20,21,true,[11])]
    (by decide +kernel) trivial

theorem s60 : Excludes 12 6 26 0x133a7a011aab455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x133a7a011aab455719184668785641132301 1 [(54,0x0,0x36133a7a011aab455719184668785641132301)] [] [(18,0,1,false,[1]),(21,0,1,false,[1]),(22,0,1,false,[1]),(23,0,1,false,[1]),(25,0,1,false,[]),(27,0,1,false,[]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,16,9,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(55,16,16,false,[]),(57,16,16,true,[9]),(59,16,17,true,[11]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,4,5,false,[5]),(103,5,7,false,[6]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,0,9,false,[1]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s9,trivial⟩

theorem s61 : Excludes 12 6 26 0x45499b343b3a7a5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x45499b343b3a7a5719184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(18,2,3,false,[1]),(21,4,11,false,[1]),(22,21,23,true,[6]),(23,5,7,false,[1]),(25,16,26,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(86,4,11,false,[]),(87,5,7,false,[5]),(89,16,18,false,[]),(103,5,7,false,[6]),(105,16,26,true,[9]),(121,16,18,false,[])]
    (by decide +kernel) trivial

theorem s62 : Excludes 12 6 26 0x50b1017473a7a5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x50b1017473a7a5719184668785641132301 2 [(55,0xab9a7b675b4b35261908,0x53844142649196b6ba40946486876542203210),(87,0xab7a594b34231a08,0x91b17097b6a6a9869552756486876542203210)] [] [(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,0,18,false,[]),(54,0,9,true,[6]),(57,0,18,true,[9]),(59,16,17,true,[11]),(86,0,18,false,[]),(89,20,21,true,[9]),(91,16,5,false,[]),(103,21,23,true,[7]),(105,20,21,true,[9]),(107,16,17,true,[11]),(121,16,18,false,[]),(123,16,17,true,[11]),(155,16,17,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x354814244619696bab04494668785624022301 0x53844142649196b6ba40946486876542203210 s34 (by decide +kernel),MirrorLayer.mirror 0x191b07796b6a9a685925574668785624022301 0x91b17097b6a6a9869552756486876542203210 s38 (by decide +kernel),trivial⟩

theorem s63 : Excludes 12 6 26 0x57151b0117477a5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x57151b0117477a5719184668785641132301 2 [(37,0x0,0x2557151b0117477a5719184668785641132301),(55,0x0,0x3757151b0117477a5719184668785641132301),(58,0xab7a594b34231a08,0x91b17097b6a6a9869552756486876542203210)] [] [(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,0,4,false,[]),(89,0,5,false,[]),(90,0,1,false,[]),(91,0,5,false,[]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,0,9,true,[10]),(107,16,17,true,[3,11]),(121,16,4,true,[3,9]),(122,21,22,true,[10]),(123,16,17,true,[3,11]),(154,0,1,true,[10]),(155,16,17,true,[3,11]),(171,16,17,true,[3,11])]
    (by decide +kernel) ⟨s10,s11,MirrorLayer.mirror 0x191b07796b6a9a685925574668785624022301 0x91b17097b6a6a9869552756486876542203210 s38 (by decide +kernel),trivial⟩

theorem s64 : Excludes 12 6 26 0x373b3a1517477a5719184668785641132301 :=
  ChargeStep.useChild 0x373b3a1517477a5719184668785641132301 0x6175b7709896a6a79552756486876542203210 0xab8a796a584a362b1903 27 (by decide +kernel) (MirrorLayer.mirror 0x16577b0789696a7a5925574668785624022301 0x6175b7709896a6a79552756486876542203210 s40 (by decide +kernel))

theorem s65 : Excludes 12 6 26 0x14133a7a011aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x14133a7a011aab5719184668785641132301 2 [(54,0x0,0x3614133a7a011aab5719184668785641132301)] [] [(35,2,3,false,[2]),(36,0,1,false,[2]),(38,2,3,false,[2]),(39,16,9,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(52,0,1,false,[]),(55,16,16,false,[]),(57,16,16,true,[9]),(59,16,17,true,[11]),(70,0,1,false,[4]),(71,0,1,false,[4]),(73,0,1,false,[]),(75,0,1,false,[]),(103,5,7,false,[5,6]),(105,0,10,true,[9]),(107,0,9,true,[11]),(121,16,18,false,[]),(123,0,9,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s12,trivial⟩

theorem s66 : Excludes 12 6 26 0x36133a7a011aab5719184668785641132301 :=
  ChargeStep.useChild 0x36133a7a011aab5719184668785641132301 0x3614133a7a011aab5719184668785641132301 0x2412 4 (by decide +kernel) (s12)

theorem s67 : Excludes 12 6 26 0x47133a7a011aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x47133a7a011aab5719184668785641132301 1 [(54,0x2412,0x3614133a7a011aab5719184668785641132301)] [] [(18,0,1,false,[1]),(22,0,1,false,[1]),(23,0,1,false,[1]),(25,0,1,false,[]),(27,0,1,false,[]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(55,16,4,false,[]),(57,16,16,true,[9]),(59,16,17,true,[11]),(103,5,7,false,[5]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,4,9,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s12,trivial⟩

theorem s68 : Excludes 12 6 26 0x17473b7b011aab5719184668785641132301 :=
  ChargeStep.useChild 0x17473b7b011aab5719184668785641132301 0x1217473b7b011aab5719184668785641132301 0x0 1 (by decide +kernel) (s13)

theorem s69 : Excludes 12 6 26 0x133a7a011a4aab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x133a7a011a4aab5719184668785641132301 1 [(54,0x2412,0x3614133a7a011aab5719184668785641132301)] [] [(18,0,1,false,[1]),(22,0,1,false,[1]),(23,0,1,false,[1]),(25,0,1,false,[]),(27,0,1,false,[]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,9,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(55,16,16,false,[]),(57,16,16,true,[9]),(59,16,16,true,[11]),(103,5,7,false,[5,6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,4,9,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s12,trivial⟩

theorem s70 : Excludes 12 6 26 0x1a0117473b7bab5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x1a0117473b7bab5719184668785641132301 1 [(21,0x0,0x151a0117473b7bab5719184668785641132301)] [] [(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,9,true,[6]),(55,0,1,true,[7]),(57,16,16,true,[9]),(58,16,17,true,[10]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,16,17,true,[10]),(121,16,18,false,[]),(122,16,17,true,[10]),(154,16,17,true,[10])]
    (by decide +kernel) ⟨s14,trivial⟩

theorem s71 : Excludes 12 6 26 0x6bab151a1339794557184668785641132301 :=
  LayerReplay.replay validSix complete 0x6bab151a1339794557184668785641132301 0 [(86,0x6a5736271505,0x2a6842164619696bab04494668785624022301),(90,0xab9b7a6a5b4a35231801,0xb947b7a6a77570978652756486876542203210)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(35,16,21,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,16,26,false,[2]),(42,2,3,false,[2]),(53,16,16,false,[]),(54,16,21,true,[6]),(55,16,16,false,[]),(58,16,4,true,[10]),(87,5,7,false,[5]),(103,5,7,false,[6]),(106,21,23,false,[]),(122,5,7,false,[7])]
    (by decide +kernel) ⟨s33,MirrorLayer.mirror 0x9b747b6a7a5707796825574668785624022301 0xb947b7a6a77570978652756486876542203210 s42 (by decide +kernel),trivial⟩

theorem s72 : Excludes 12 6 26 0x6b351b3b3a39794557184668785641132301 :=
  LayerReplay.replay validSix complete 0x6b351b3b3a39794557184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(21,4,10,false,[1]),(22,21,23,false,[]),(23,5,7,false,[1]),(26,16,25,true,[10]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,16,27,false,[2]),(42,2,3,false,[2]),(86,5,10,false,[]),(87,16,18,false,[5]),(90,16,4,false,[]),(103,5,7,false,[6]),(106,16,25,true,[10]),(122,16,16,false,[])]
    (by decide +kernel) trivial

theorem s73 : Excludes 12 6 26 0x6b6a3937171a9a4557184668785641132301 :=
  LayerReplay.replay validSix complete 0x6b6a3937171a9a4557184668785641132301 0 [(53,0xab8a7867564735271405,0x1326691b6b6a9a684a04494668785624022301),(54,0x0,0x366b6a3937171a9a4557184668785641132301),(155,0xab9b8a6a5748291605,0x527551b1107174a77591816486876514313210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(21,16,16,false,[1]),(22,16,16,false,[1]),(25,16,16,false,[]),(27,5,7,false,[1]),(37,16,4,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(86,16,4,false,[5]),(89,16,4,false,[]),(91,16,18,false,[]),(105,5,11,false,[6])]
    (by decide +kernel) ⟨s28,s15,MirrorLayer.mirror 0x2557151b0117477a5719184668785641132301 0x527551b1107174a77591816486876514313210 s10 (by decide +kernel),trivial⟩

theorem s74 : Excludes 12 6 26 0x3b1a01171bab477957184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b1a01171bab477957184668785641132301 1 [(21,0x0,0x3b151a01171bab477957184668785641132301),(57,0x9a796757453725,0x34161b066b6a9a685925574668785624022301)] [] [(35,16,4,false,[]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(54,16,16,true,[6]),(55,16,18,false,[]),(58,0,18,false,[1]),(103,20,21,true,[7]),(105,21,22,true,[9]),(106,16,17,true,[10]),(121,21,22,true,[9]),(122,16,17,true,[10]),(154,16,17,true,[10])]
    (by decide +kernel) ⟨s16,s35,trivial⟩

theorem s75 : Excludes 12 6 26 0x599b6a3717491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x599b6a3717491a9a57184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(19,16,16,false,[]),(22,5,7,false,[1]),(25,16,16,false,[1]),(27,5,7,false,[1]),(35,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[2]),(43,2,3,false,[2]),(54,21,23,true,[6]),(57,5,11,false,[3]),(59,4,25,true,[11]),(105,5,11,false,[6]),(107,25,26,true,[11]),(155,16,5,false,[])]
    (by decide +kernel) trivial

theorem s76 : Excludes 12 6 26 0x55b3a1519491a9a57184668785641132301 :=
  ChargeStep.useChild 0x55b3a1519491a9a57184668785641132301 0x9babb3055b4557141a19184668785641132301 0xab 19 (by decide +kernel) (s6)

theorem s77 : Excludes 12 6 26 0x3b5b3a1519491a9a57184668785641132301 :=
  ChargeStep.useChild 0x3b5b3a1519491a9a57184668785641132301 0x9babb3055b4557141a19184668785641132301 0x9a8979674536251202 5 (by decide +kernel) (s6)

theorem s78 : Excludes 12 6 26 0x3b6a5b1519491a9a57184668785641132301 :=
  ChargeStep.useChild 0x3b6a5b1519491a9a57184668785641132301 0x9babb3055b4557141a19184668785641132301 0x9a8979674536251202 5 (by decide +kernel) (s6)

theorem s79 : Excludes 12 6 26 0x3b6b6a1519491a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b6b6a1519491a9a57184668785641132301 0 [(53,0x0,0x353b6b6a1519491a9a57184668785641132301),(55,0x7967564735271505,0x1926691b6b6a9a684a04494668785624022301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(54,16,16,false,[]),(57,16,25,true,[9]),(86,16,16,false,[5]),(87,4,9,false,[]),(89,16,5,false,[]),(103,5,11,false,[6]),(105,5,11,false,[6]),(121,25,26,true,[9])]
    (by decide +kernel) ⟨s18,s29,trivial⟩

theorem s80 : Excludes 12 6 26 0x5a151b133979499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x5a151b133979499a57184668785641132301 0 [(5,0x0,0x55a151b133979499a57184668785641132301),(37,0x1202,0x55a151b133979499a57184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(11,0,1,false,[0]),(35,16,21,false,[]),(38,2,3,false,[2]),(39,16,16,false,[2]),(43,2,3,false,[2]),(53,16,16,false,[]),(54,16,21,true,[6]),(55,16,16,false,[]),(59,5,11,false,[5]),(86,16,18,false,[5]),(87,16,16,false,[5]),(91,16,18,false,[]),(103,4,9,false,[6]),(107,20,21,true,[3,11]),(123,16,18,false,[])]
    (by decide +kernel) ⟨s19,s19,trivial⟩

theorem s81 : Excludes 12 6 26 0x13bab19599b499a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x13bab19599b499a57184668785641132301 1 [(23,0x0,0x17013bab19599b499a57184668785641132301),(57,0x89796745362512,0x9babb3055b4557141a19184668785641132301)] [] [(18,0,1,false,[1]),(19,4,25,false,[]),(22,21,23,true,[6]),(25,0,1,false,[]),(26,25,26,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,25,true,[6]),(55,16,25,true,[7]),(58,16,16,false,[]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,25,26,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s20,s6,trivial⟩

theorem s82 : Excludes 12 6 26 0x1535393a7aab499a57184668785641132301 :=
  ChargeStep.useChild 0x1535393a7aab499a57184668785641132301 0x101535393a7aab499a57184668785641132301 0x0 1 (by decide +kernel) (s21)

theorem s83 : Excludes 12 6 26 0x3a15133b7b477a9a57184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a15133b7b477a9a57184668785641132301 0 [(89,0xab7a6a5b4a35231801,0xb947b7a6a77570978652756486876542203210)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(41,2,3,false,[2]),(53,16,25,false,[]),(54,20,21,true,[6]),(55,16,4,false,[]),(57,16,27,false,[]),(86,21,23,true,[6]),(87,16,18,false,[]),(103,5,6,false,[6]),(105,21,23,true,[9]),(121,16,18,false,[7])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x9b747b6a7a5707796825574668785624022301 0xb947b7a6a77570978652756486876542203210 s42 (by decide +kernel),trivial⟩

theorem s84 : Excludes 12 6 26 0x5915133b7b477a9a57184668785641132301 :=
  ChargeStep.useChild 0x5915133b7b477a9a57184668785641132301 0x505915133b7b477a9a57184668785641132301 0x0 5 (by decide +kernel) (s22)

theorem s85 : Excludes 12 6 26 0x1517011aab39451959184668785641132301 :=
  LayerReplay.replay validSix complete 0x1517011aab39451959184668785641132301 2 [(90,0x9b6b594b36231a08,0x91b16096b6a6a9869552756486876542203210)] [] [(35,16,21,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(53,0,18,false,[]),(54,16,21,true,[6]),(55,16,17,true,[7]),(58,16,10,false,[]),(59,16,16,true,[11]),(86,5,7,false,[]),(87,4,5,false,[]),(91,25,26,true,[11]),(103,16,17,true,[7]),(106,20,21,true,[10]),(107,21,23,true,[11]),(122,16,17,true,[10]),(123,16,17,true,[11]),(171,5,9,false,[])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x191b06696b6a9a685925574668785624022301 0x91b16096b6a6a9869552756486876542203210 s37 (by decide +kernel),trivial⟩

theorem s86 : Excludes 12 6 26 0x3b15176b456a1a599a184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b15176b456a1a599a184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(53,5,7,false,[]),(54,16,16,false,[]),(55,16,23,true,[7]),(57,25,26,true,[9]),(86,16,4,false,[5]),(87,4,5,false,[]),(89,4,7,false,[]),(103,5,11,false,[6]),(105,5,11,false,[6]),(121,25,26,true,[9])]
    (by decide +kernel) trivial

theorem s87 : Excludes 12 6 26 0x141a19696bab684a04494668785624022301 :=
  LayerReplay.replay validSix complete 0x141a19696bab684a04494668785624022301 2 [] [] [(35,0,0,false,[]),(36,0,0,false,[2]),(37,0,2,false,[2]),(38,0,2,false,[2]),(39,0,2,false,[2]),(42,0,2,false,[2]),(52,9,11,false,[]),(53,5,6,false,[3]),(54,18,19,true,[6]),(55,7,8,false,[3]),(58,16,17,true,[10]),(69,5,6,false,[4]),(70,0,1,false,[]),(71,7,8,false,[4]),(74,0,9,false,[]),(86,5,6,false,[5]),(87,5,6,false,[5]),(90,5,6,false,[5]),(103,7,8,false,[6]),(106,16,17,false,[]),(122,7,8,false,[7])]
    (by decide +kernel) trivial

theorem s88 : Excludes 12 6 26 0x19898bab45b64aab04494668785624022301 :=
  LayerReplay.replay validSix complete 0x19898bab45b64aab04494668785624022301 1 [] [] [(18,0,2,false,[1]),(19,16,17,true,[3]),(21,5,6,false,[1]),(23,7,8,false,[1]),(24,16,17,false,[]),(26,16,21,false,[]),(35,0,0,false,[]),(37,0,2,false,[2]),(39,0,2,false,[2]),(40,0,2,false,[2]),(42,0,2,false,[2]),(53,5,6,false,[]),(55,7,8,false,[3]),(56,0,18,true,[8]),(58,9,10,false,[]),(87,5,6,false,[5]),(88,5,6,false,[5]),(90,5,6,false,[]),(120,7,8,false,[7]),(122,7,8,false,[7]),(138,0,10,false,[])]
    (by decide +kernel) trivial

theorem s89 : Excludes 12 6 26 0x6842164619696bab04494668785624022301 :=
  LayerReplay.replay validSix complete 0x6842164619696bab04494668785624022301 1 [] [] [(18,0,1,false,[1]),(19,0,1,false,[1]),(21,0,1,false,[1]),(22,0,1,false,[1]),(23,0,1,false,[1]),(26,0,1,false,[1]),(35,0,9,false,[]),(37,5,6,false,[2]),(38,0,2,false,[]),(39,7,8,false,[2]),(42,9,10,false,[2]),(53,5,6,false,[3]),(54,0,20,true,[6]),(55,7,8,false,[3]),(58,9,10,false,[3]),(86,16,25,false,[]),(87,5,6,false,[5]),(90,5,6,false,[5]),(103,16,25,false,[]),(106,9,10,false,[6]),(122,7,8,false,[7])]
    (by decide +kernel) trivial

theorem s90 : Excludes 12 6 26 0x577b0789696a7a5925574668785624022301 :=
  LayerReplay.replay validSix complete 0x577b0789696a7a5925574668785624022301 1 [(103,0xab9a7b5b493a2a1808,0x651797b943b3a3a55191816486876514313210),(107,0x6b3b13,0x16577b0789696a7a5925574668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(22,16,17,true,[6]),(23,16,17,true,[7]),(24,16,17,true,[8]),(27,16,17,true,[11]),(52,5,6,false,[3]),(54,18,19,true,[6]),(55,18,19,true,[7]),(56,0,0,true,[8]),(59,18,19,true,[11]),(70,5,6,false,[4]),(71,4,5,false,[4]),(72,0,25,false,[]),(75,5,6,false,[4]),(104,0,21,false,[]),(120,20,21,false,[]),(123,4,5,false,[]),(139,0,11,false,[])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x5671799b343b3a5a1519184668785641132301 0x651797b943b3a3a55191816486876514313210 s27 (by decide +kernel),s40,trivial⟩

theorem s91 : Excludes 12 6 26 0x7a07795b45a6599a25574668785624022301 :=
  LayerReplay.replay validSix complete 0x7a07795b45a6599a25574668785624022301 1 [(87,0xab9b89796845362515,0x2557151b0117477a5719184668785641132301),(138,0x685747,0x4b747b6a7a5707796825574668785624022301),(171,0xab8b79685b4a38281707,0x63b6a693737194a1a975816486876514313210)] [] [(19,16,17,true,[3]),(21,9,11,false,[1]),(23,5,7,false,[]),(25,16,17,true,[9]),(26,16,17,true,[10]),(27,16,17,true,[11]),(53,9,11,false,[3]),(55,5,7,false,[]),(57,18,19,true,[9]),(58,18,19,true,[10]),(59,18,19,true,[11]),(89,5,6,false,[]),(90,5,6,false,[]),(121,0,0,false,[]),(123,9,10,false,[7]),(154,20,25,true,[10]),(155,0,0,true,[11])]
    (by decide +kernel) ⟨s10,s41,MirrorLayer.mirror 0x366b6a393717491a9a57184668785641132301 0x63b6a693737194a1a975816486876514313210 s17 (by decide +kernel),trivial⟩

theorem s92 : Excludes 12 6 26 0x1b6b6a7a055725599a684668785624022301 :=
  LayerReplay.replay validSix complete 0x1b6b6a7a055725599a684668785624022301 1 [(25,0x6957493913,0x361b07796b6a9a685925574668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,0,2,false,[1]),(22,16,17,false,[]),(23,9,10,false,[1]),(52,5,6,false,[3]),(53,0,2,false,[3]),(54,9,11,false,[3]),(55,9,10,false,[3]),(57,18,19,true,[9]),(69,0,2,false,[4]),(70,5,6,false,[4]),(71,4,7,false,[4]),(73,5,6,false,[4]),(86,0,2,false,[5]),(87,0,2,false,[]),(89,0,2,false,[]),(103,9,10,false,[6]),(105,9,11,false,[6]),(121,4,7,false,[])]
    (by decide +kernel) ⟨s39,trivial⟩

theorem s93 : Excludes 12 6 26 0x1b066b6a7a5725599a684668785624022301 :=
  LayerReplay.replay validSix complete 0x1b066b6a7a5725599a684668785624022301 1 [(22,0x46,0x141b066b6a7a5725599a684668785624022301),(25,0x6957493913,0x361b07796b6a9a685925574668785624022301),(105,0x9a8a7a675747,0x5819898bab24b64aab04494668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(23,9,10,false,[1]),(52,5,6,false,[3]),(54,9,11,false,[]),(55,9,10,false,[3]),(57,18,19,true,[9]),(70,5,6,false,[4]),(71,4,7,false,[4,5]),(73,5,6,false,[4]),(103,9,10,false,[6]),(121,4,7,false,[5])]
    (by decide +kernel) ⟨s44,s39,s32,trivial⟩

theorem s94 : Excludes 12 6 26 0x69099b6a7a5725599a684668785624022301 :=
  ChargeStep.useChild 0x69099b6a7a5725599a684668785624022301 0x1969099b6a7a5725599a684668785624022301 0x0 25 (by decide +kernel) (s25)

theorem s95 : Excludes 12 6 26 0x9a796b099b5b25599a684668785624022301 :=
  LayerReplay.replay validSix complete 0x9a796b099b5b25599a684668785624022301 1 [(87,0x7a695b4737291508,0x6441a19196b6ba86a440946486876542203210),(106,0x0,0x6a9a796b099b5b25599a684668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,2,5,false,[]),(22,16,17,true,[6]),(25,9,10,false,[1]),(52,5,6,false,[3]),(53,0,5,false,[]),(54,18,19,true,[6]),(57,9,10,false,[3]),(69,0,2,false,[4]),(70,0,27,false,[]),(73,5,6,false,[4]),(86,0,23,false,[]),(89,0,2,false,[]),(105,9,10,false,[6])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x46141a19696bab684a04494668785624022301 0x6441a19196b6ba86a440946486876542203210 s31 (by decide +kernel),s26,trivial⟩

theorem s96 : Excludes 12 6 26 0x6a9a79099b5b25599a684668785624022301 :=
  LayerReplay.replay validSix complete 0x6a9a79099b5b25599a684668785624022301 1 [(87,0x7a685b4738281606,0x3171936331b3b99594a9816486876514313210),(107,0x0,0x6a9a796b099b5b25599a684668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,2,5,false,[]),(22,16,17,true,[6]),(25,9,10,false,[1]),(52,5,6,false,[3]),(53,0,5,false,[]),(54,0,20,true,[6]),(57,9,10,false,[3]),(69,0,2,false,[4]),(70,0,25,false,[]),(73,5,6,false,[4]),(86,4,5,false,[5]),(89,0,2,false,[]),(105,20,21,false,[])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x13173936133b9b59499a184668785641132301 0x3171936331b3b99594a9816486876514313210 s23 (by decide +kernel),s26,trivial⟩

theorem s97 : Excludes 12 6 26 0xab9a79099b5b25599a684668785624022301 :=
  LayerReplay.replay validSix complete 0xab9a79099b5b25599a684668785624022301 1 [(87,0x9a5b4637291508,0x6441a19196b6ba86a440946486876542203210),(106,0x0,0x6a9a796b099b5b25599a684668785624022301)] [] [(19,16,17,true,[3]),(20,5,6,false,[1]),(21,2,5,false,[]),(22,16,17,true,[6]),(25,9,10,false,[1]),(26,16,17,true,[10]),(52,5,6,false,[3]),(53,0,5,false,[]),(54,0,20,true,[6]),(57,9,10,false,[3]),(58,0,27,true,[10]),(69,0,2,false,[4]),(73,5,6,false,[4]),(74,5,6,false,[4]),(86,0,23,false,[]),(89,0,2,false,[]),(90,0,2,false,[]),(105,9,10,false,[6]),(154,0,7,false,[7])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x46141a19696bab684a04494668785624022301 0x6441a19196b6ba86a440946486876542203210 s31 (by decide +kernel),s26,trivial⟩

theorem s98 : Excludes 12 6 26 0x795a4559099b25599a684668785624022301 :=
  ChargeStep.useChild 0x795a4559099b25599a684668785624022301 0x156b455aab7a07796825574668785624022301 0xab9b69563a16 25 (by decide +kernel) (s43)

theorem s99 : Excludes 12 6 26 0x69794559099b25599a684668785624022301 :=
  LayerReplay.replay validSix complete 0x69794559099b25599a684668785624022301 1 [(90,0xab9b69563a16,0x156b455aab7a07796825574668785624022301)] [] [(19,16,17,true,[3]),(21,16,17,true,[5]),(22,16,17,true,[6]),(26,16,17,true,[10]),(27,16,17,true,[11]),(53,18,19,true,[5]),(54,18,19,true,[6]),(58,18,19,true,[10]),(59,18,19,true,[11]),(86,23,24,false,[]),(91,21,22,true,[11]),(106,23,24,true,[10]),(107,21,22,true,[11]),(171,21,22,true,[11])]
    (by decide +kernel) ⟨s43,trivial⟩

theorem s100 : Excludes 12 6 26 0x6a17670557256b9b599a4668785624022301 :=
  ChargeStep.useChild 0x6a17670557256b9b599a4668785624022301 0x9361b160b6a6a9869552756486876542203210 0xab8978695b46352a1408 5 (by decide +kernel) (MirrorLayer.mirror 0x39161b066b6a9a685925574668785624022301 0x9361b160b6a6a9869552756486876542203210 s36 (by decide +kernel))

theorem s101 : Excludes 12 6 26 0x79565798077b277a79486889672445022301 :=
  LayerReplay.replay validSix complete 0x79565798077b277a79486889672445022301 1 [] [(103,0xab9a5b47362a1408,0x31b160b6a6a9869552756486876542203210)] [(19,16,17,true,[3]),(20,2,4,false,[]),(22,16,17,true,[6]),(23,16,17,true,[7]),(26,16,17,true,[10]),(27,16,17,true,[11]),(52,0,4,false,[]),(54,18,19,true,[6]),(55,18,19,true,[7]),(58,0,4,true,[10]),(59,18,19,true,[11]),(70,0,6,false,[4]),(71,0,2,false,[]),(74,6,8,false,[4]),(75,6,8,false,[4]),(106,0,2,false,[]),(107,0,6,false,[]),(122,0,2,true,[10]),(123,0,20,true,[11]),(171,22,24,true,[11])]
    (by decide +kernel) trivial

theorem s102 : Excludes 12 6 26 0x47499b343b3a5a1519184668785641132301 :=
  early validSix 0x47499b343b3a5a1519184668785641132301 0x499b343b3a5a1519184668785641132301 0 (71,16,21,false,[4]) (by decide +kernel)

theorem s103 : Excludes 12 6 26 0x5635373a5a141aab19184668785641132301 :=
  early validSix 0x5635373a5a141aab19184668785641132301 0x35373a5a141aab19184668785641132301 0 (86,5,7,false,[5]) (by decide +kernel)

theorem s104 : Excludes 12 6 26 0x13691b6b6a9a684a04494668785624022301 :=
  early validSix 0x13691b6b6a9a684a04494668785624022301 0x691b6b6a9a684a04494668785624022301 0 (19,16,17,true,[3]) (by decide +kernel)

theorem s105 : Excludes 12 6 26 0x1b577b7a0779685925574668785624022301 :=
  early validSix 0x1b577b7a0779685925574668785624022301 0x577b7a0779685925574668785624022301 0 (27,16,17,true,[11]) (by decide +kernel)

theorem s106 : Excludes 12 6 26 0x13676b9b077a685925574668785624022301 :=
  early validSix 0x13676b9b077a685925574668785624022301 0x676b9b077a685925574668785624022301 0 (19,16,17,true,[3]) (by decide +kernel)

theorem s107 : Excludes 12 6 26 0x131b066b6a9a685925574668785624022301 :=
  early validSix 0x131b066b6a9a685925574668785624022301 0x1b066b6a9a685925574668785624022301 0 (19,16,17,true,[3]) (by decide +kernel)

theorem s108 : Excludes 12 6 26 0x461b066b6a9a685925574668785624022301 :=
  early validSix 0x461b066b6a9a685925574668785624022301 0x1b066b6a9a685925574668785624022301 0 (70,5,6,false,[4]) (by decide +kernel)

theorem s109 : Excludes 12 6 26 0x151b066b6a9a685925574668785624022301 :=
  early validSix 0x151b066b6a9a685925574668785624022301 0x1b066b6a9a685925574668785624022301 0 (21,4,5,false,[1]) (by decide +kernel)

theorem s110 : Excludes 12 6 26 0x451b066b6a9a685925574668785624022301 :=
  early validSix 0x451b066b6a9a685925574668785624022301 0x1b066b6a9a685925574668785624022301 0 (69,4,5,false,[4]) (by decide +kernel)

theorem s111 : Excludes 12 6 26 0x141b066b6a9a685925574668785624022301 :=
  early validSix 0x141b066b6a9a685925574668785624022301 0x1b066b6a9a685925574668785624022301 0 (20,5,6,false,[1]) (by decide +kernel)

theorem s112 : Excludes 12 6 26 0x4956696b6a9a685925574668785624022301 :=
  early validSix 0x4956696b6a9a685925574668785624022301 0x56696b6a9a685925574668785624022301 0 (73,5,6,false,[4]) (by decide +kernel)

theorem s113 : Excludes 12 6 26 0x141b9b577aab685925574668785624022301 :=
  early validSix 0x141b9b577aab685925574668785624022301 0x1b9b577aab685925574668785624022301 0 (20,5,6,false,[1]) (by decide +kernel)

theorem s114 : Excludes 12 6 26 0x7a1b9b577aab685925574668785624022301 :=
  early validSix 0x7a1b9b577aab685925574668785624022301 0x1b9b577aab685925574668785624022301 0 (122,0,2,false,[0]) (by decide +kernel)

theorem s115 : Excludes 12 6 26 0x576979077bab685925574668785624022301 :=
  early validSix 0x576979077bab685925574668785624022301 0x6979077bab685925574668785624022301 0 (87,0,20,false,[5]) (by decide +kernel)

theorem s116 : Excludes 12 6 26 0x568b6b6a7a07795925574668785624022301 :=
  early validSix 0x568b6b6a7a07795925574668785624022301 0x8b6b6a7a07795925574668785624022301 0 (86,4,5,false,[5]) (by decide +kernel)

theorem s117 : Excludes 12 6 26 0x5778676bab07795925574668785624022301 :=
  early validSix 0x5778676bab07795925574668785624022301 0x78676bab07795925574668785624022301 0 (87,0,2,false,[]) (by decide +kernel)

theorem s118 : Excludes 12 6 26 0x7956676b6a077a5925574668785624022301 :=
  charge validSix 0x7956676b6a077a5925574668785624022301 5 6 true 9 4 (by decide +kernel)

theorem s119 : Excludes 12 6 26 0x9a47796b9b077a5925574668785624022301 :=
  early validSix 0x9a47796b9b077a5925574668785624022301 0x47796b9b077a5925574668785624022301 0 (154,0,11,false,[]) (by decide +kernel)

theorem s120 : Excludes 12 6 26 0x3b1906696a7aab5925574668785624022301 :=
  early validSix 0x3b1906696a7aab5925574668785624022301 0x1906696a7aab5925574668785624022301 0 (59,18,19,true,[11]) (by decide +kernel)

theorem s121 : Excludes 12 6 26 0x5789796b077bab5925574668785624022301 :=
  early validSix 0x5789796b077bab5925574668785624022301 0x89796b077bab5925574668785624022301 0 (87,0,20,false,[5]) (by decide +kernel)

theorem s122 : Excludes 12 6 26 0x696701171b9bab5925574668785624022301 :=
  early validSix 0x696701171b9bab5925574668785624022301 0x6701171b9bab5925574668785624022301 0 (105,16,17,false,[]) (by decide +kernel)

theorem s123 : Excludes 12 6 26 0x9b477b7a5707796825574668785624022301 :=
  early validSix 0x9b477b7a5707796825574668785624022301 0x477b7a5707796825574668785624022301 0 (155,21,22,true,[11]) (by decide +kernel)

theorem s124 : Excludes 12 6 26 0x5b455aab7a07796825574668785624022301 :=
  early validSix 0x5b455aab7a07796825574668785624022301 0x455aab7a07796825574668785624022301 0 (91,5,6,false,[]) (by decide +kernel)

theorem s125 : Excludes 12 6 26 0x7a5a96477aab077925574668785624022301 :=
  early validSix 0x7a5a96477aab077925574668785624022301 0x5a96477aab077925574668785624022301 0 (122,5,6,false,[]) (by decide +kernel)

theorem s126 : Excludes 12 6 26 0x5879055b45a6599a25574668785624022301 :=
  early validSix 0x5879055b45a6599a25574668785624022301 0x79055b45a6599a25574668785624022301 0 (88,0,2,false,[]) (by decide +kernel)

theorem s127 : Excludes 12 6 26 0x788bab0779a6599a25574668785624022301 :=
  charge validSix 0x788bab0779a6599a25574668785624022301 21 27 false 5 8 (by decide +kernel)

theorem s128 : Excludes 12 6 26 0x195957077b9b6a9a25574668785624022301 :=
  early validSix 0x195957077b9b6a9a25574668785624022301 0x5957077b9b6a9a25574668785624022301 0 (25,9,11,false,[]) (by decide +kernel)

theorem s129 : Excludes 12 6 26 0x17077a577b27799a68574668785624022301 :=
  early validSix 0x17077a577b27799a68574668785624022301 0x77a577b27799a68574668785624022301 0 (23,5,11,false,[]) (by decide +kernel)

theorem s130 : Excludes 12 6 26 0x696b7b599b077a9a68574668785624022301 :=
  early validSix 0x696b7b599b077a9a68574668785624022301 0x6b7b599b077a9a68574668785624022301 0 (105,5,9,false,[6]) (by decide +kernel)

theorem s131 : Excludes 12 6 26 0x89088b8a795aa625599a4668785624022301 :=
  early validSix 0x89088b8a795aa625599a4668785624022301 0x88b8a795aa625599a4668785624022301 0 (137,21,22,true,[9]) (by decide +kernel)

theorem s132 : Excludes 12 6 26 0x13984559099ba625599a4668785624022301 :=
  early validSix 0x13984559099ba625599a4668785624022301 0x984559099ba625599a4668785624022301 0 (19,16,17,true,[3]) (by decide +kernel)

theorem s133 : Excludes 12 6 26 0x19796856256b099b599a4668785624022301 :=
  early validSix 0x19796856256b099b599a4668785624022301 0x796856256b099b599a4668785624022301 0 (25,16,17,true,[9]) (by decide +kernel)

theorem s134 : Excludes 12 6 26 0x3a17670557256b9b599a4668785624022301 :=
  early validSix 0x3a17670557256b9b599a4668785624022301 0x17670557256b9b599a4668785624022301 0 (58,18,19,true,[10]) (by decide +kernel)

theorem s135 : Excludes 12 6 26 0x7a07795a576b25ab599a4668785624022301 :=
  early validSix 0x7a07795a576b25ab599a4668785624022301 0x7795a576b25ab599a4668785624022301 0 (122,20,9,false,[7]) (by decide +kernel)

theorem s136 : Excludes 12 6 26 0xab565b25785a055779486889672445022301 :=
  charge validSix 0xab565b25785a055779486889672445022301 6 8 false 4 11 (by decide +kernel)

theorem s137 : Excludes 12 6 26 0x144b343a37571519184668785641132301 :=
  LayerReplay.replay validSix complete 0x144b343a37571519184668785641132301 0 [(171,0xab9b8b796a56483b231901,0x759897b670b7ba9552756486876542203210)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(36,16,5,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(70,5,6,false,[4]),(73,16,18,false,[]),(74,16,4,false,[]),(75,16,5,false,[]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,4,5,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x5789796b077bab5925574668785624022301 0x759897b670b7ba9552756486876542203210 s121 (by decide +kernel),trivial⟩

theorem s138 : Excludes 12 6 26 0x9b455aab177a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b455aab177a1519184668785641132301 0 [(58,0x0,0x9b453a5aab177a1519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[]),(90,0,1,false,[0]),(103,5,7,false,[6]),(105,20,23,true,[9]),(106,20,21,true,[10]),(121,5,7,false,[7]),(122,4,7,false,[]),(154,21,22,true,[10])]
    (by decide +kernel) ⟨s48,trivial⟩

theorem s139 : Excludes 12 6 26 0x9b1557455bab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b1557455bab1519184668785641132301 0 [(55,0x0,0x9b371557455bab1519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[]),(89,4,5,false,[]),(90,4,5,false,[5]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,21,22,true,[9]),(122,21,22,false,[]),(154,20,21,false,[])]
    (by decide +kernel) ⟨s49,trivial⟩

theorem s140 : Excludes 12 6 26 0x57a5b4557141a19184668785641132301 :=
  ChargeStep.useChild 0x57a5b4557141a19184668785641132301 0x41b160b6a6a9869552756486876542203210 0x9b7b67574b38231a08 19 (by decide +kernel) (MirrorLayer.mirror 0x141b066b6a9a685925574668785624022301 0x41b160b6a6a9869552756486876542203210 s111 (by decide +kernel))

theorem s141 : Excludes 12 6 26 0x3a7a5b4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7a5b4557141a19184668785641132301 0 [(5,0x0,0x53a7a5b4557141a19184668785641132301),(37,0x1202,0x53a7a5b4557141a19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,16,26,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,16,26,true,[11]),(86,16,9,false,[]),(87,16,16,false,[5]),(89,16,18,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,5,7,false,[7]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s50,s50,trivial⟩

theorem s142 : Excludes 12 6 26 0x3b7a5b4557141a19184668785641132301 :=
  ChargeStep.useChild 0x3b7a5b4557141a19184668785641132301 0x41b160b6a6a9869552756486876542203210 0xab8b7a5b4a35271803 5 (by decide +kernel) (MirrorLayer.mirror 0x141b066b6a9a685925574668785624022301 0x41b160b6a6a9869552756486876542203210 s111 (by decide +kernel))

theorem s143 : Excludes 12 6 26 0x3b7b5b4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b7b5b4557141a19184668785641132301 0 [(5,0xab9a7b6b5b453a2412,0x79565798077b277a79486889672445022301),(37,0xab9a7b6b5b453a1404,0x79565798077b277a79486889672445022301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,16,false,[]),(54,16,27,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(58,16,27,true,[10]),(86,16,9,false,[]),(87,16,18,false,[5]),(89,16,18,false,[]),(90,16,9,false,[5]),(103,5,7,false,[6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,5,7,false,[7]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s101,s101,trivial⟩

theorem s144 : Excludes 12 6 26 0x3bab5b4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3bab5b4557141a19184668785641132301 0 [(5,0x0,0x3b05ab5b4557141a19184668785641132301),(37,0x1202,0x3b05ab5b4557141a19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,16,false,[]),(54,16,26,true,[6]),(55,16,26,true,[7]),(57,16,16,true,[9]),(58,16,16,false,[]),(86,16,9,false,[]),(87,16,18,false,[5]),(89,16,18,false,[]),(90,16,9,false,[5]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,26,27,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s51,s51,trivial⟩

theorem s145 : Excludes 12 6 26 0x9bab5b4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x9bab5b4557141a19184668785641132301 0 [(5,0xab9b7b6b5a4b3a251a08,0x51b160b6a6a9869552756486876542203210),(37,0xab9b7b6b584b382a1805,0x51b160b6a6a9869552756486876542203210)] [] [(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[]),(90,4,5,false,[]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,25,26,true,[9]),(122,26,27,true,[10]),(154,20,21,false,[])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x151b066b6a9a685925574668785624022301 0x51b160b6a6a9869552756486876542203210 s109 (by decide +kernel),MirrorLayer.mirror 0x151b066b6a9a685925574668785624022301 0x51b160b6a6a9869552756486876542203210 s109 (by decide +kernel),trivial⟩

theorem s146 : Excludes 12 6 26 0x353b7b4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x353b7b4557141a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,16,16,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,9,false,[]),(55,16,18,false,[3]),(57,16,18,false,[]),(58,4,5,false,[]),(86,16,27,true,[6]),(87,16,16,false,[]),(89,16,4,true,[9]),(90,16,27,true,[10]),(103,5,7,false,[6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,5,7,false,[7]),(154,20,21,true,[10])]
    (by decide +kernel) trivial

theorem s147 : Excludes 12 6 26 0x7a3bab4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x7a3bab4557141a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,4,5,false,[]),(54,16,26,true,[6]),(57,16,18,true,[9]),(58,16,26,true,[10]),(86,16,9,false,[]),(89,16,18,false,[]),(90,4,9,false,[]),(105,20,21,true,[9]),(106,21,22,true,[10]),(154,16,4,true,[10])]
    (by decide +kernel) trivial

theorem s148 : Excludes 12 6 26 0x3a7aab4557141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7aab4557141a19184668785641132301 0 [(53,0x9b67564535,0x5635373a5a141aab19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(54,21,23,true,[6]),(57,16,4,true,[9]),(86,16,9,false,[]),(89,16,18,false,[]),(105,20,21,true,[9])]
    (by decide +kernel) ⟨s103,trivial⟩

theorem s149 : Excludes 12 6 26 0x3b7b477a15571a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b7b477a15571a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(37,16,9,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(41,16,21,false,[]),(53,5,9,false,[3]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,4,5,true,[9]),(86,16,9,false,[]),(87,16,16,false,[5]),(89,16,18,false,[]),(103,5,6,false,[6]),(105,20,21,true,[9]),(121,16,18,false,[])]
    (by decide +kernel) trivial

theorem s150 : Excludes 12 6 26 0x7a473b7b15571a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x7a473b7b15571a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(37,16,9,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(41,16,21,false,[]),(53,16,9,false,[]),(54,21,23,true,[6]),(55,16,4,false,[]),(57,16,4,true,[9]),(86,16,9,false,[]),(87,16,16,false,[5]),(89,16,18,false,[]),(103,4,11,false,[6]),(105,20,21,true,[9]),(121,16,18,false,[])]
    (by decide +kernel) trivial

theorem s151 : Excludes 12 6 26 0x3a7a477b15571a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7a477b15571a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,9,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,5,false,[]),(54,16,26,true,[6]),(55,16,16,false,[]),(57,16,26,true,[9]),(59,16,26,true,[11]),(86,16,9,false,[]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,16,9,false,[]),(103,4,11,false,[6]),(105,20,21,true,[9]),(107,21,22,true,[11]),(121,16,18,false,[]),(123,0,1,false,[0]),(155,16,4,true,[11])]
    (by decide +kernel) trivial

theorem s152 : Excludes 12 6 26 0x7a4a3bab15571a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x7a4a3bab15571a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,16,9,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,5,false,[]),(54,16,26,true,[6]),(55,16,4,false,[]),(57,16,18,true,[9]),(58,16,26,true,[10]),(86,16,9,false,[]),(87,16,16,false,[5]),(89,16,18,false,[]),(90,16,9,false,[]),(103,4,11,false,[6]),(105,20,21,true,[9]),(106,21,22,true,[10]),(121,16,18,false,[]),(154,16,4,true,[10])]
    (by decide +kernel) trivial

theorem s153 : Excludes 12 6 26 0x477a3bab15571a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x477a3bab15571a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,16,9,false,[2]),(38,2,3,false,[2]),(39,16,4,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,5,false,[]),(54,16,26,true,[6]),(55,16,4,false,[]),(57,16,18,true,[9]),(58,16,26,true,[10]),(86,16,9,false,[]),(87,16,16,false,[5]),(89,16,18,false,[]),(90,16,9,false,[]),(103,16,11,false,[]),(105,16,11,true,[9]),(106,21,22,true,[10]),(121,16,18,false,[]),(122,0,1,false,[0]),(154,16,4,true,[10])]
    (by decide +kernel) trivial

theorem s154 : Excludes 12 6 26 0x3a7a4aab15571a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7a4aab15571a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(37,16,9,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(41,16,21,false,[]),(53,16,9,false,[]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(86,16,9,false,[]),(87,16,16,false,[5]),(89,16,18,false,[]),(103,4,11,false,[6]),(105,20,21,true,[9]),(121,16,18,false,[])]
    (by decide +kernel) trivial

theorem s155 : Excludes 12 6 26 0x473a7aab15571a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x473a7aab15571a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(37,16,9,false,[2]),(38,2,3,false,[2]),(39,16,4,false,[2]),(41,16,21,false,[]),(53,16,9,false,[]),(54,21,23,true,[6]),(55,16,4,false,[]),(57,16,4,true,[9]),(86,16,9,false,[]),(87,16,16,false,[5]),(89,16,18,false,[]),(103,16,11,false,[]),(105,16,11,true,[9]),(121,16,18,false,[])]
    (by decide +kernel) trivial

theorem s156 : Excludes 12 6 26 0xab3b3a3714175719184668785641132301 :=
  LayerReplay.replay validSix complete 0xab3b3a3714175719184668785641132301 0 [(52,0x0,0xab343b3a3714175719184668785641132301),(53,0x0,0xab353b3a3714175719184668785641132301),(107,0x9b8a7b6759463b2a1803,0xb175b7a77097869552756486876542203210),(155,0x9b8b786759473b231801,0xba65b55287a5507597848698764254203210)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(36,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(70,16,9,false,[]),(74,16,9,false,[4]),(105,20,21,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s52,s53,MirrorLayer.mirror 0x1b577b7a0779685925574668785624022301 0xb175b7a77097869552756486876542203210 s105 (by decide +kernel),MirrorLayer.mirror 0xab565b25785a055779486889672445022301 0xba65b55287a5507597848698764254203210 s136 (by decide +kernel),trivial⟩

theorem s157 : Excludes 12 6 26 0x6bab3a3714175719184668785641132301 :=
  LayerReplay.replay validSix complete 0x6bab3a3714175719184668785641132301 0 [(58,0x9b8a7b6759463b2a1803,0xb175b7a77097869552756486876542203210)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(36,16,26,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(52,16,9,false,[3]),(54,21,23,false,[]),(57,16,18,false,[]),(70,4,9,false,[4]),(74,16,9,false,[4]),(105,20,21,true,[9]),(106,21,23,false,[]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x1b577b7a0779685925574668785624022301 0xb175b7a77097869552756486876542203210 s105 (by decide +kernel),trivial⟩

theorem s158 : Excludes 12 6 26 0x343aab3714175719184668785641132301 :=
  LayerReplay.replay validSix complete 0x343aab3714175719184668785641132301 0 [(171,0x0,0xab343b3a3714175719184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(36,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(70,9,10,false,[]),(73,16,18,false,[]),(74,16,4,false,[]),(75,4,9,false,[]),(105,16,10,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s52,trivial⟩

theorem s159 : Excludes 12 6 26 0x353aab3714175719184668785641132301 :=
  LayerReplay.replay validSix complete 0x353aab3714175719184668785641132301 0 [(171,0x0,0xab353b3a3714175719184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(36,2,3,false,[2]),(37,16,16,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(69,16,16,false,[4]),(70,16,9,false,[]),(74,16,4,false,[]),(75,4,9,false,[4]),(86,16,10,false,[]),(89,16,18,false,[]),(90,16,16,false,[]),(91,16,5,false,[]),(105,16,10,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s53,trivial⟩

theorem s160 : Excludes 12 6 26 0xab4b343a37175719184668785641132301 :=
  LayerReplay.replay validSix complete 0xab4b343a37175719184668785641132301 0 [(20,0x9a89786a5b4639231801,0x75969770b7ba869552756486876542203210),(69,0xab9a7b69564938231b01,0x75969770b7ba869552756486876542203210),(107,0x0,0x6bab4b343a37175719184668785641132301),(155,0x6915,0x6bab4b343a37175719184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(36,16,16,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(70,4,10,false,[4]),(73,16,18,false,[]),(74,0,1,false,[0]),(105,20,21,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x576979077bab685925574668785624022301 0x75969770b7ba869552756486876542203210 s115 (by decide +kernel),MirrorLayer.mirror 0x576979077bab685925574668785624022301 0x75969770b7ba869552756486876542203210 s115 (by decide +kernel),s54,s54,trivial⟩

theorem s161 : Excludes 12 6 26 0xab133b3a37175719184668785641132301 :=
  LayerReplay.replay validSix complete 0xab133b3a37175719184668785641132301 0 [(52,0x0,0xab343b3a3714175719184668785641132301),(69,0x694535,0xab353b3a3714175719184668785641132301),(74,0x34,0x144aab343a37175719184668785641132301),(107,0x0,0x6bab133b3a37175719184668785641132301),(155,0x0,0x9bab133b3a37175719184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(6,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(35,16,9,false,[2]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(54,5,7,false,[3,5]),(57,16,18,false,[]),(58,16,9,false,[]),(105,16,10,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s52,s53,s55,s56,s57,trivial⟩

theorem s162 : Excludes 12 6 26 0xab343b3a37175719184668785641132301 :=
  LayerReplay.replay validSix complete 0xab343b3a37175719184668785641132301 0 [(20,0x0,0xab343b3a3714175719184668785641132301),(69,0x69453515,0xab343b3a3714175719184668785641132301),(107,0x0,0x6bab343b3a37175719184668785641132301),(155,0x6915,0x6bab343b3a37175719184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(36,16,4,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(70,16,10,false,[]),(73,16,18,false,[]),(74,0,1,false,[0]),(105,16,10,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s52,s52,s58,s58,trivial⟩

theorem s163 : Excludes 12 6 26 0x6bab3b3a37175719184668785641132301 :=
  ChargeStep.useChild 0x6bab3b3a37175719184668785641132301 0xb175b7a77097869552756486876542203210 0xab9a8a7b6759483b2a1603 4 (by decide +kernel) (MirrorLayer.mirror 0x1b577b7a0779685925574668785624022301 0xb175b7a77097869552756486876542203210 s105 (by decide +kernel))

theorem s164 : Excludes 12 6 26 0x133aab4537175719184668785641132301 :=
  LayerReplay.replay validSix complete 0x133aab4537175719184668785641132301 0 [(171,0x694535,0xab353b3a3714175719184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(35,16,9,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(53,16,16,false,[3]),(54,5,7,false,[3]),(57,16,18,false,[]),(58,16,16,false,[]),(59,16,9,false,[]),(89,16,18,false,[]),(90,16,4,false,[]),(91,4,5,false,[5]),(105,16,10,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s53,trivial⟩

theorem s165 : Excludes 12 6 26 0x353aab4537175719184668785641132301 :=
  LayerReplay.replay validSix complete 0x353aab4537175719184668785641132301 0 [(171,0x69453515,0xab343b3a3714175719184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,16,4,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,16,10,false,[]),(89,16,18,false,[]),(90,16,4,false,[]),(91,4,5,false,[]),(105,16,10,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s52,trivial⟩

theorem s166 : Excludes 12 6 26 0x133a4aab37175719184668785641132301 :=
  LayerReplay.replay validSix complete 0x133a4aab37175719184668785641132301 0 [(171,0x8a786a5b4936231801,0x75969770b7ba869552756486876542203210)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(35,16,9,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(54,21,23,true,[6]),(57,16,18,false,[]),(58,16,16,false,[]),(59,4,9,false,[]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x576979077bab685925574668785624022301 0x75969770b7ba869552756486876542203210 s115 (by decide +kernel),trivial⟩

theorem s167 : Excludes 12 6 26 0x353a4aab37175719184668785641132301 :=
  LayerReplay.replay validSix complete 0x353a4aab37175719184668785641132301 0 [(171,0xab9a7b69564938231b01,0x75969770b7ba869552756486876542203210)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,16,16,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,4,10,false,[]),(89,16,18,false,[]),(90,16,16,false,[]),(91,4,5,false,[]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x576979077bab685925574668785624022301 0x75969770b7ba869552756486876542203210 s115 (by decide +kernel),trivial⟩

theorem s168 : Excludes 12 6 26 0x5b15133a7a455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x5b15133a7a455719184668785641132301 0 [(5,0x0,0x55b15133a7a455719184668785641132301),(37,0x1202,0x55b15133a7a455719184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,16,26,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,16,26,true,[11]),(86,16,9,false,[]),(87,16,16,false,[5]),(89,16,18,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,5,7,false,[7]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s59,s59,trivial⟩

theorem s169 : Excludes 12 6 26 0x3717011aab455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3717011aab455719184668785641132301 1 [] [] [(18,0,1,false,[1]),(19,16,16,false,[]),(21,0,1,false,[1]),(22,0,1,false,[1]),(25,0,1,false,[]),(26,0,1,false,[]),(27,0,1,false,[]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,16,17,true,[6]),(57,16,17,true,[9]),(58,16,17,true,[10]),(59,16,17,true,[11]),(89,16,18,false,[]),(90,16,4,false,[5]),(91,4,5,false,[5]),(105,16,10,true,[9]),(106,21,23,true,[10]),(107,21,23,true,[11]),(154,0,10,false,[1]),(155,16,18,true,[11]),(171,0,9,false,[1])]
    (by decide +kernel) trivial

theorem s170 : Excludes 12 6 26 0x3a7a011aab455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7a011aab455719184668785641132301 1 [(19,0x0,0x133a7a011aab455719184668785641132301)] [] [(18,0,1,false,[1]),(21,0,1,false,[1]),(22,21,23,true,[6]),(23,18,9,false,[1]),(25,0,1,false,[]),(27,0,1,false,[]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,16,9,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,26,27,true,[11]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,4,5,false,[5]),(103,5,7,false,[6]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,16,9,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s60,trivial⟩

theorem s171 : Excludes 12 6 26 0x3b7b011aab455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b7b011aab455719184668785641132301 1 [] [] [(18,0,1,false,[1]),(19,4,26,false,[]),(21,0,1,false,[1]),(22,21,23,true,[6]),(23,5,7,false,[1]),(25,0,1,false,[]),(26,0,1,false,[]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,4,false,[]),(54,16,9,true,[6]),(55,16,16,false,[]),(57,16,16,true,[9]),(58,16,9,false,[]),(87,16,18,false,[5]),(89,16,18,false,[]),(90,16,4,false,[5]),(103,5,7,false,[6]),(105,16,10,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,5,7,false,[7]),(154,16,10,false,[])]
    (by decide +kernel) trivial

theorem s172 : Excludes 12 6 26 0x3a7a151aab455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a7a151aab455719184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,16,9,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,26,27,true,[11]),(86,16,9,false,[]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,4,5,false,[]),(103,5,7,false,[6]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,16,9,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s173 : Excludes 12 6 26 0x3b7b151aab455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b7b151aab455719184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,4,false,[]),(54,16,9,true,[6]),(55,16,16,false,[]),(57,16,16,true,[9]),(58,16,9,false,[]),(86,16,9,false,[]),(87,16,18,false,[5]),(89,16,18,false,[]),(90,16,9,false,[5]),(103,5,7,false,[6]),(105,16,10,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,5,7,false,[7]),(154,16,10,false,[])]
    (by decide +kernel) trivial

theorem s174 : Excludes 12 6 26 0x9b7b151aab455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b7b151aab455719184668785641132301 0 [] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[]),(90,4,5,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,20,21,false,[]),(122,5,7,false,[7]),(154,25,26,true,[10])]
    (by decide +kernel) trivial

theorem s175 : Excludes 12 6 26 0x15133a7aab455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x15133a7aab455719184668785641132301 0 [(91,0xab9a796b574b36231801,0x758776b6ba70979552756486876542203210)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,20,21,true,[6,9]),(57,16,4,true,[9]),(59,21,22,true,[11]),(86,16,9,false,[]),(89,16,18,false,[]),(105,20,21,true,[9]),(107,21,23,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x5778676bab07795925574668785624022301 0x758776b6ba70979552756486876542203210 s117 (by decide +kernel),trivial⟩

theorem s176 : Excludes 12 6 26 0x17133a7aab455719184668785641132301 :=
  LayerReplay.replay validSix complete 0x17133a7aab455719184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,16,9,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,20,21,true,[6,9]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,21,22,true,[11]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,4,5,false,[5]),(103,5,7,false,[6]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,16,9,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s177 : Excludes 12 6 26 0x1014343b3a7a5719184668785641132301 :=
  ChargeStep.useChild 0x1014343b3a7a5719184668785641132301 0x141b066b6a9a685925574668785624022301 0x794636261505 27 (by decide +kernel) (s111)

theorem s178 : Excludes 12 6 26 0x149b343b3a7a5719184668785641132301 :=
  ChargeStep.useChild 0x149b343b3a7a5719184668785641132301 0x141b066b6a9a685925574668785624022301 0x794636261505 1 (by decide +kernel) (s111)

theorem s179 : Excludes 12 6 26 0x7b1017473a7a5719184668785641132301 :=
  LayerReplay.replay validSix complete 0x7b1017473a7a5719184668785641132301 0 [(3,0xab7a6b564b281803,0xa7b1b975a7ba869552756486876542203210),(55,0xab9a69574539291207,0x141b9b577aab685925574668785624022301)] [] [(2,0,1,false,[0]),(6,21,23,true,[6]),(7,18,9,false,[0]),(9,0,1,false,[]),(11,0,1,false,[]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,9,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(54,21,23,true,[6]),(57,16,4,true,[9]),(59,0,1,true,[11]),(103,21,23,true,[7]),(105,20,21,true,[9]),(107,0,1,true,[11]),(121,16,18,false,[]),(155,16,27,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x7a1b9b577aab685925574668785624022301 0xa7b1b975a7ba869552756486876542203210 s114 (by decide +kernel),s113,trivial⟩

#print axioms s179
end JointLayer
