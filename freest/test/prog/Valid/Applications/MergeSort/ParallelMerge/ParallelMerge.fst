{- |
Module      : MergeSortParallelMerge
Description : Parallel merge sort with parallel merging for integer lists
Author      : João Rodrigues
-}
-- to run with 8 threads use freest +RTS -N8 -RTS ParallelMerge.fst
{-# INCLUDE "../merge-sort-core.fst" #-}

chunkCount : Int
chunkCount = 8

mergeThreshold : Int
mergeThreshold = 4

-- Finds the insertion position of a key in a sorted list range.
rank : [Int] -> Int -> Int -> Int -> Int
rank values low high key
    | low >= high = low
    | otherwise =
        let middle = (low + high) / 2 in
        if values !! middle < key
        then rank values (middle + 1) high key
        else rank values low middle key

-- Merges two sorted lists in parallel, bounded by the thread budget.
parallelMerge : Int -> [Int] -> [Int] -> [Int]
parallelMerge threads values1 values2
    | threads <= 1 || length values1 + length values2 <= mergeThreshold = merge values1 values2
    | length values1 < length values2 = parallelMerge threads values2 values1
    | otherwise =
        let len1 = length values1 in
        let len2 = length values2 in
        let middle1 = len1 / 2 in
        let pivot = values1 !! middle1 in
        let middle2 = rank values2 0 len2 pivot in
        let (left1, rest1) = splitAt middle1 values1 in
        let (_ :: right1) = rest1 in
        let (left2, right2) = splitAt middle2 values2 in
        let leftThreads = threads / 2 in
        let rightThreads = threads - leftThreads in
        let child = forkWith mergeWorker in
        let child = send (leftThreads, left1, left2) child in
        let rightSorted = parallelMerge rightThreads right1 right2 in
        let leftSorted = receiveAndWait @[Int] child in
        leftSorted ++ (pivot :: rightSorted)
    where
        mergeWorker : (?(Int, [Int], [Int]); ![Int]; Close) -> ()
        mergeWorker c =
            let ((threads, values1, values2), c) = receive c in
            let sorted = parallelMerge threads values1 values2 in
            sendAndClose sorted c

-- Sorts a list in parallel, bounded by the available chunk budget.
parallelMergeSort : Int -> [Int] -> [Int]
parallelMergeSort chunks values
    | chunks <= 1 || length values <= 1 = mergeSort values
    | otherwise =
        let (left, right) = split values in
        let leftChunks = chunks / 2 in
        let rightChunks = chunks - leftChunks in
        let child = forkWith sortWorker in
        let child = send (leftChunks, left) child in
        let rightSorted = parallelMergeSort rightChunks right in
        let leftSorted = receiveAndWait @[Int] child in
        parallelMerge chunks leftSorted rightSorted
    where
        sortWorker : (?(Int, [Int]); ![Int]; Close) -> ()
        sortWorker c =
            let ((chunks, values), c) = receive c in
            let sorted = parallelMergeSort chunks values in
            sendAndClose sorted c

main : ()
main = print (parallelMergeSort chunkCount exampleValues)
