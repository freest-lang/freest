{- |
Module      : MergeSortParallelMerge
Description : Parallel merge sort with parallel merging for integer lists
Author      : João Rodrigues
-}
-- to run with 8 threads use freest +RTS -N8 -RTS merge-sort-parallel-merge.fst
{-# INCLUDE "../merge-sort-core.fst" #-}

chunkCount : Int
chunkCount = 8

mergeThreshold : Int
mergeThreshold = 4

listIndex : Int -> [Int] -> Int
listIndex 0 (value :: _) = value
listIndex index (_ :: values) = listIndex (index - 1) values
listIndex _ [] = error "list index out of bounds"

splitAtAux : Int -> [Int] -> [Int] -> ([Int], [Int])
splitAtAux count values prefix
    | count <= 0 = (reverseOnto prefix [], values)
splitAtAux _ [] prefix = (reverseOnto prefix [], [])
splitAtAux count (value :: values) prefix =
    splitAtAux (count - 1) values (value :: prefix)

splitAt : Int -> [Int] -> ([Int], [Int])
splitAt count values = splitAtAux count values []

lowerBound : [Int] -> Int -> Int -> Int -> Int
lowerBound values low high key
    | low >= high = low
    | otherwise =
        let middle = (low + high) / 2 in
        if listIndex middle values < key
        then lowerBound values (middle + 1) high key
        else lowerBound values low middle key

parallelMerge : Int -> [Int] -> Int -> [Int] -> [Int]
parallelMerge len1 values1 len2 values2
    | len1 == 0 = values2
    | len2 == 0 = values1
    | len1 + len2 <= mergeThreshold = merge values1 values2
    | len1 < len2 = parallelMerge len2 values2 len1 values1
    | otherwise =
        let middle1 = len1 / 2 in
        let pivot = listIndex middle1 values1 in
        let middle2 = lowerBound values2 0 len2 pivot in
        let (left1, rest1) = splitAt middle1 values1 in
        let (_ :: right1) = rest1 in
        let (left2, right2) = splitAt middle2 values2 in
        let child = forkWith mergeWorker in
        let child = send (middle1, left1, middle2, left2) child in
        let rightSorted = parallelMerge (len1 - middle1 - 1) right1 (len2 - middle2) right2 in
        let leftSorted = receiveAndWait @[Int] child in
        leftSorted ++ (pivot :: rightSorted)
    where
        mergeWorker : (?(Int, [Int], Int, [Int]); ![Int]; Close) -> ()
        mergeWorker c =
            let ((len1, values1, len2, values2), c) = receive c in
            let sorted = parallelMerge len1 values1 len2 values2 in
            sendAndClose sorted c

parallelMergeSort : Int -> Int -> [Int] -> [Int]
parallelMergeSort chunks count values
    | chunks <= 1 || count <= 1 = mergeSort values
    | otherwise =
        let (left, right) = split values in
        let leftCount = (count + 1) / 2 in
        let rightCount = count / 2 in
        let leftChunks = chunks / 2 in
        let rightChunks = chunks - leftChunks in
        let child = forkWith sortWorker in
        let child = send (leftChunks, leftCount, left) child in
        let rightSorted = parallelMergeSort rightChunks rightCount right in
        let leftSorted = receiveAndWait @[Int] child in
        parallelMerge leftCount leftSorted rightCount rightSorted
    where
        sortWorker : (?(Int, Int, [Int]); ![Int]; Close) -> ()
        sortWorker c =
            let ((chunks, count, values), c) = receive c in
            let sorted = parallelMergeSort chunks count values in
            sendAndClose sorted c

main : ()
main = print (parallelMergeSort chunkCount 10 exampleValues)
